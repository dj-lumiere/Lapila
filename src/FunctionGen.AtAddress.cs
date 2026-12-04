namespace Lapila;

/// Memory at a fixed address (`x: @T <- value at address`, `x: @T at address`): a device's registers or a frame buffer,
/// outside every manager. The name is a view whose memory nothing gives back. An optimizer may read memory once for
/// several reads, or drop a write nobody reads, so the view and every view taken from it are read with peek_volatile
/// and written with poke_volatile only, and a plain read or write is a build error. The view isn't handed to a routine,
/// kept in a value, or returned, because whoever gets it would read it with peek: the routine takes the address and
/// makes its own view with `at`.
public sealed partial class FunctionGen
{
    /// The names that view memory at a fixed address, and the views taken from them.
    private readonly HashSet<string> _atViews = [];

    /// The calls whose result views the same memory as their receiver.
    private static readonly HashSet<string> AtParts = ["stride", "offset", "getslot", "getslice", "getview"];

    private void EmitAtAddress(BindStmt b, AtAddressExpr placed)
    {
        var written = b.Type;
        if (written is not { Name: "PointedCell" or "PointedSlice", Path: null, ReadOnly: false, Args: [TypeArgType elemRef] })
            throw Err(Li.AtAddress, b.Pos, $"memory at an address is seen through a view, and no manager lends it: {b.Name}: @{TypeName(written)} "
                + (placed.Value is null ? "at ..." : "<- ... at ..."));
        var elem = Resolve(elemRef.Type);
        if (Entities.Holds(elem))
            throw Err(Li.AtAddress, b.Pos, $"nothing gives memory at an address back, so nothing would end what a {elem.Name} holds there: "
                + "put numbers, records of them and addresses at an address");
        var pos = b.Pos;
        string address = $"$address{_tmp++}";
        EmitStmt(new BindStmt(address, TypeRef.Simple("Addr", pos), placed.Address, pos));
        var first = new MethodCallExpr(new ValueRef(address, pos), "to",
            [new TypeRef("PointedCell", [new TypeArgType(elemRef.Type)], pos)], [], pos);
        if (written.Name == "PointedCell")
        {
            EmitStmt(new BindStmt(b.Name, written, first, pos) { Source = b.Source });
            _atViews.Add(b.Name);
            if (placed.Value is { } value)
                EmitStmt(new ExprStmt(new MethodCallExpr(new ValueRef(b.Name, pos), "poke_volatile", [], [value], pos), pos) { Source = b.Source });
            return;
        }
        // A span takes its count from the array literal written into it: `[0] * n` puts n zeros there.
        if (placed.Value is not ArrayLit { IsTuple: false } literal || literal.Elements.Count == 0)
            throw Err(Li.AtAddress, b.Pos, $"a span at an address takes its count from the array literal written there: {b.Name}: {written} <- [0] * n at ..., "
                + $"or view a count the build knows without writing: {b.Name}: @Items[{elemRef.Type}, 16] at ...");
        int each = literal.Elements.Count;
        var u64 = TypeRef.Simple("U64", pos);
        string? repeat = null;
        Expr count = new IntLit(each, pos);
        if (literal.Repeat is not null)
        {
            repeat = $"$repeat{_tmp++}";
            EmitStmt(new BindStmt(repeat, u64, literal.Repeat, pos));
            count = each == 1 ? new ValueRef(repeat, pos) : new BinaryExpr("*", new ValueRef(repeat, pos), new IntLit(each, pos), pos);
        }
        string counted = $"$count{_tmp++}";
        EmitStmt(new BindStmt(counted, u64, count, pos));
        EmitStmt(new BindStmt(b.Name, written, new NsCallExpr(written, "construct", [], [first, new ValueRef(counted, pos)], pos) { ArgNames = ["data", "count"] }, pos)
        {
            Source = b.Source,
        });
        _atViews.Add(b.Name);
        // Each element is made once, then written to every place it goes.
        var made = new List<string>();
        foreach (var element in literal.Elements)
        {
            string name = $"$element{_tmp++}";
            EmitStmt(new BindStmt(name, elemRef.Type, element, pos));
            made.Add(name);
        }
        Stmt Write(Expr index, int k) => new ExprStmt(new MethodCallExpr(
            new MethodCallExpr(new ValueRef(b.Name, pos), "getslot", [], [index], pos), "poke_volatile", [], [new ValueRef(made[k], pos)], pos), pos);
        if (repeat is null)
        {
            for (int k = 0; k < each; k++) EmitStmt(Write(new IntLit(k, pos), k));
            return;
        }
        string round = $"$round{_tmp++}";
        var body = new List<Stmt>();
        for (int k = 0; k < each; k++)
        {
            Expr index = each == 1 ? new ValueRef(round, pos)
                : new BinaryExpr("+", new BinaryExpr("*", new ValueRef(round, pos), new IntLit(each, pos), pos), new IntLit(k, pos), pos);
            body.Add(Write(index, k));
        }
        EmitStmt(new LoopStmt(LoopKind.For, null, [], body, null, pos)
        {
            Var = round, VarType = u64, VarPos = pos, Source = new RangeExpr(new IntLit(0, pos), new ValueRef(repeat, pos), false, null, pos),
        });
    }

    private static string TypeName(TypeRef t) => t is { Args: [TypeArgType inner] } && t.Name is "BorrowedCell" or "PointedCell" ? inner.ToString() : t.ToString();

    /// Whether `e` is a view of memory at an address: such a name, or a part of one.
    private bool AtRooted(Expr e) => e switch
    {
        ValueRef r => _atViews.Contains(r.Name),
        FieldExpr f => AtRooted(f.Base),
        IndexExpr i => AtRooted(i.Base),
        MethodCallExpr { Name: var name } m when AtParts.Contains(name) => AtRooted(m.Receiver),
        MethodCallExpr { Name: "to", TypeArgs: [{ Name: "PointedCell" or "PointedSlice" }] } m => AtRooted(m.Receiver),
        _ => false,
    };

    /// The name a view of memory at an address comes from.
    private static string AtRoot(Expr e) => e switch
    {
        ValueRef r => r.Name,
        FieldExpr f => AtRoot(f.Base),
        IndexExpr i => AtRoot(i.Base),
        MethodCallExpr m => AtRoot(m.Receiver),
        _ => "it",
    };

    /// The line's uses of views of memory at an address: only volatile reads and writes, and parts of the view, which
    /// a binding may name (and then follows the same rule).
    private void CheckAtViews(Stmt s)
    {
        foreach (var top in Bodies.Exprs(s))
            if (!(s is BindStmt bound && ReferenceEquals(top, bound.Value)) && ExprTree.All(top).OfType<AtAddressExpr>().FirstOrDefault() is { } stray)
                throw Err(Li.AtAddress, stray.Pos, "memory at an address is named by a binding of its own, a view: regs: @T <- value at address");
        if (_atViews.Count == 0) return;
        foreach (var top in Bodies.Exprs(s))
        {
            // A binding of a part of the view names a view that follows the same rule.
            if (s is BindStmt bind && ReferenceEquals(top, bind.Value) && AtRooted(top))
            {
                _atViews.Add(bind.Name);
                CheckAtUses(top, asWhole: true);
                continue;
            }
            CheckAtUses(top, asWhole: false);
        }
        if (s is FillStmt fill && AtRooted(fill.Place))
            throw AtPlainUse(fill.Pos, AtRoot(fill.Place));
    }

    private void CheckAtUses(Expr e, bool asWhole)
    {
        if (!asWhole && AtRooted(e))
            throw Err(Li.AtAddress, e.Pos, $"'{AtRoot(e)}' views memory at an address, and what keeps or returns it would read it with peek, which "
                + $"an optimizer may leave out: hand the view to a routine that reads it with peek_volatile, or hand over the address "
                + $"({AtRoot(e)}.to[Addr]()) and view it there with at");
        switch (e)
        {
            case MethodCallExpr m when AtRooted(m.Receiver):
                // A routine of the view's own (`regs.enable()`) is checked with its body once every routine is built.
                if (PlainMemoryRoutine(m.Name)) throw AtPlainUse(m.Pos, AtRoot(m.Receiver));
                CheckAtReceiver(m.Receiver);
                CheckAtArgs(m.Args, ByValue(m));
                return;
            case MethodCallExpr m when m.Args.Any(AtRooted) && PlainMemoryRoutine(m.Name):
                throw AtPlainUse(m.Pos, AtRoot(m.Args.First(AtRooted)));
            case MethodCallExpr m:
                CheckAtUses(m.Receiver, false);
                CheckAtArgs(m.Args, ByValue(m));
                return;
            case CallExpr c:
                CheckAtArgs(c.Args, false);
                return;
            case NsCallExpr n:
                CheckAtArgs(n.Args, false);
                return;
            case GetItemExpr g when AtRooted(g.Base):
                throw AtPlainUse(g.Pos, AtRoot(g.Base));
            case RecordLit r:
                foreach (var (_, v, _) in r.Fields) CheckAtUses(v, false);
                return;
        }
        if (asWhole || AtRooted(e))
        {
            CheckAtReceiver(e);
            return;
        }
        foreach (var child in ExprTree.Children(e)) CheckAtUses(child, false);
    }

    /// Whether `m` calls a routine value (`f.call(regs)`), whose body the build can't name.
    private bool ByValue(MethodCallExpr m) => m.Name == "call" && InferQuiet(m.Receiver) is CallableType;

    /// The arguments of a call: a view of memory at an address handed to a routine is checked with the routine's body
    /// once every routine is built (EscapeCheck), and one handed to a routine value is refused here.
    private void CheckAtArgs(List<Expr> args, bool byValue)
    {
        foreach (var a in args)
        {
            if (AtRooted(a))
            {
                if (byValue)
                    throw Err(Li.AtAddress, a.Pos, $"'{AtRoot(a)}' views memory at an address, and a routine value may read it with peek, which an "
                        + $"optimizer may leave out: call the routine by its name, or hand over the address ({AtRoot(a)}.to[Addr]())");
                CheckAtReceiver(a);
                continue;
            }
            CheckAtUses(a, false);
        }
    }

    /// The parts of a view chain (`regs.ctrl.stride(i)`): their own arguments are checked, the chain itself is the view.
    private void CheckAtReceiver(Expr e)
    {
        switch (e)
        {
            case FieldExpr f: CheckAtReceiver(f.Base); break;
            case IndexExpr i:
                CheckAtReceiver(i.Base);
                CheckAtUses(i.Index, false);
                break;
            case MethodCallExpr m:
                CheckAtReceiver(m.Receiver);
                foreach (var a in m.Args) CheckAtUses(a, false);
                break;
        }
    }

    private CompileError AtPlainUse(Pos pos, string root) =>
        Err(Li.AtAddress, pos, $"'{root}' views memory at an address, which an optimizer may read once or not write at all: read it with "
            + $"peek_volatile() and write it with poke_volatile(v)");
}
