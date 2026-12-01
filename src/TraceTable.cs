using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;

namespace Lapila;

/// The crash trace read from the stack: a traced build keeps nothing while it runs. When something crashes (or a failure
/// is thrown), the running flow's frame pointers are followed to the return addresses of the calls it is in, and a
/// table the builder wrote says, for the return address of each call a traced routine makes, which routines the call
/// is in and where: one frame for the routine that makes it, and one more for each traced routine LLVM inlined it
/// into, with the line and column of the call in each. The normal path pays for the frame pointers only.
///
/// The table is made in two steps around LLVM's code generation, for the Revare and Mielia builder too:
///
/// 1. Annotate, on the optimized IR. The builder names its traced routines in the named metadata `!lapila.trace`
///    (`!{!subprogram, !"name", !"file", i32 hidesPosition}`), and gives each call a traced routine makes the debug
///    location of the call. For every call whose location (with the locations it was inlined at) is in a traced
///    routine, the chain of frames is collected, and the call's location gets a discriminator that names the chain.
///    Every routine gets `"frame-pointer"="all"` and no tail calls, so each call keeps a frame record. The frames and
///    chains go into the module as constants (`lapila_trace_chains`, `lapila_trace_frames`).
/// 2. Patch the assembly. After each call instruction whose `.loc` carries such a discriminator, a label marks the
///    return address. The table (`lapila_trace_table`) lists, per section, each routine's start and end and each
///    marked return address with its chain, as 32-bit offsets from the entry (read-only, no relocation at load).
///
/// Where the walk isn't ready (other platforms, the debug JIT, a program without an operating system) the builder keeps
/// the shadow stack instead: Supports is the one switch.
public static class TraceTable
{
    /// What a traced routine's frame shows: its name and its file, and no line when the routine is a library routine
    /// named by the library.
    public sealed record FrameInfo(string Name, string File, bool HidesPosition = false);

    /// The column a shared stop's call carries: the crash's own place then gives the innermost frame its line and
    /// column, since the one call stands for every line that jumps to it.
    public const int PlaceColumn = 65535;

    /// The named metadata a builder lists its traced routines in.
    public const string NamedMetadata = "!lapila.trace";

    public const string TableSymbol = "lapila_trace_table";

    /// A library base's table (LibraryBase), which the program's table names as its next.
    public const string BaseTableSymbol = "lapila_trace_table_base";
    public const string ChainsSymbol = "lapila_trace_chains";
    public const string FramesSymbol = "lapila_trace_frames";

    /// A chain's discriminator is this plus its index: the optimizer's own discriminators stay far below.
    public const int DiscriminatorBase = 1 << 24;

    /// Whether the crash trace of a build for this target is read from the stack (the table) instead of a shadow stack
    /// kept while the program runs: Linux on x86-64, where the frame records, the assembly the patch reads, and the
    /// walk are checked.
    public static bool Supports(string arch, string os) => arch == "x86_64" && os == "linux";

    /// Whether this IR is a table build's: it names its traced routines.
    public static bool Wanted(string ir) => ir.Contains("\n" + NamedMetadata + " = ", StringComparison.Ordinal);

    // ── Step 1: the optimized IR ───────────────────────────────────────────────────────────────────────────────────

    private static readonly Regex MetaLine = new(@"^!(\d+) = (?:distinct )?!(DILocation|DISubprogram|DILexicalBlock|DILexicalBlockFile|DIFile)\((.*)\)\s*$",
        RegexOptions.Compiled);
    private static readonly Regex Field = new(@"(\w+): (""(?:[^""\\]|\\.)*""|![0-9]+|[^,]+)", RegexOptions.Compiled);
    private static readonly Regex DbgRef = new(@", !dbg !(\d+)", RegexOptions.Compiled);
    private static readonly Regex CallLine = new(@"^\s+(?:%[^ ]+ = )?(?:tail |musttail |notail )?call ", RegexOptions.Compiled);
    private static readonly Regex DefineLine = new(@"^define [^@]*@(""[^""]+""|[-\w.$]+)\(", RegexOptions.Compiled);
    private static readonly Regex DefineDbg = new(@"!dbg !(\d+)\s*\{\s*$", RegexOptions.Compiled);
    private static readonly Regex AttrRefs = new(@"#(\d+)", RegexOptions.Compiled);

    /// A debug metadata node the chains are read from, with only the fields they use (-1 for a missing reference).
    private readonly record struct Node(NodeKind Kind, int Scope, int File, int Line, int Column, int InlinedAt);

    private enum NodeKind : byte { Location, Subprogram, LexicalBlock, LexicalBlockFile, File }

    private static readonly Regex TraceEntry = new(@"^!(\d+) = !\{!(\d+), !""((?:[^""\\]|\\.)*)"", !""((?:[^""\\]|\\.)*)"", i32 (\d+)\}\s*$",
        RegexOptions.Compiled);
    private static readonly Regex AttrGroupLine = new(@"^attributes #(\d+) = \{(.*)\}[ \t\r]*$", RegexOptions.Compiled);

    /// What step 1 gives step 2: the chains it made, and the frame of each traced routine by its symbol (for a fault,
    /// whose innermost frame is the routine the faulting instruction is in).
    /// <param name="Ir">The annotated IR, or empty when AnnotateFile wrote it to its file.</param>
    public sealed record Annotation(string Ir, int Chains, IReadOnlyDictionary<string, int> RoutineFrames)
    {
        /// The rows of the chains and frames constants: what a module that links with this one starts its own from.
        public TraceRows Rows { get; init; } = new([], []);
    }

    /// One frame use of the frames constant: a routine's name and file, and the line and column of the call (0 for a
    /// routine's own frame).
    public sealed record FrameUse(string Name, string File, int Line, int Column);

    /// The chains (first frame use, count) and the frame uses of a module's table.
    public sealed record TraceRows(IReadOnlyList<(int First, int Count)> Chains, IReadOnlyList<FrameUse> Uses);

    /// Whether the IR in this file is a table build's: it names its traced routines. The file is read a line at a time.
    public static bool WantedFile(string path) =>
        File.ReadLines(path).Any(l => l.StartsWith(NamedMetadata + " = ", StringComparison.Ordinal));

    /// Step 1: the optimized IR with each traced call's chain in its discriminator, the frame records kept, and the
    /// chains and frames as constants.
    /// <param name="prior">The rows of a module this one links with (a library base, LibraryBase): this module's
    /// chains and frames come after them, and the constants hold both, so one chain number is one chain in either
    /// module's table.</param>
    /// <param name="defineConstants">False for a module whose constants another module defines: the base's are the
    /// program's.</param>
    public static Annotation Annotate(string ir, TraceRows? prior = null, bool defineConstants = true)
    {
        var output = new StringWriter(new StringBuilder(ir.Length + 4096), CultureInfo.InvariantCulture);
        Annotation annotation = AnnotateLines(() => Lines(ir), output, prior, defineConstants);
        return annotation with { Ir = output.ToString() };
    }

    /// Step 1 on a file, written to another file. The IR is read a line at a time, twice, and never held whole: the
    /// optimized IR of a large debug build is hundreds of megabytes.
    public static Annotation AnnotateFile(string irPath, string outPath, TraceRows? prior = null, bool defineConstants = true)
    {
        using (var output = new StreamWriter(outPath, false, new UTF8Encoding(false), 1 << 16))
            return AnnotateLines(() => File.ReadLines(irPath), output, prior, defineConstants);
    }

    private static IEnumerable<string> Lines(string text)
    {
        using var reader = new StringReader(text);
        while (reader.ReadLine() is { } line) yield return line;
    }

    private static Annotation AnnotateLines(Func<IEnumerable<string>> read, TextWriter output, TraceRows? prior, bool defineConstants)
    {
        int chainBase = prior?.Chains.Count ?? 0;
        var nodes = new Dictionary<int, Node>();
        int maxId = -1;
        int maxGroup = -1;
        var entries = new Dictionary<int, (int Subprogram, FrameInfo Info)>();
        var named = new List<int>();
        // The groups of the definitions' attributes: they get the frame records.
        var defineGroups = new HashSet<int>();

        // First reading: the metadata the chains are read from, the traced routines, and the attribute groups.
        foreach (string line in read())
        {
            if (line.StartsWith("define ", StringComparison.Ordinal))
            {
                int paren = line.LastIndexOf(')');
                foreach (Match g in AttrRefs.Matches(paren >= 0 ? line[paren..] : line))
                    defineGroups.Add(int.Parse(g.Groups[1].Value, CultureInfo.InvariantCulture));
                continue;
            }
            if (line.StartsWith("attributes #", StringComparison.Ordinal) && AttrGroupLine.Match(line) is { Success: true } a)
            {
                maxGroup = Math.Max(maxGroup, int.Parse(a.Groups[1].Value, CultureInfo.InvariantCulture));
                continue;
            }
            if (line.StartsWith(NamedMetadata + " = ", StringComparison.Ordinal))
            {
                foreach (Match r in Regex.Matches(line, @"!(\d+)"))
                    named.Add(int.Parse(r.Groups[1].Value, CultureInfo.InvariantCulture));
                continue;
            }
            if (line.Length < 2 || line[0] != '!' || !char.IsDigit(line[1])) continue;
            int end = 1;
            while (end < line.Length && char.IsDigit(line[end])) end++;
            int id = int.Parse(line.AsSpan(1, end - 1), CultureInfo.InvariantCulture);
            maxId = Math.Max(maxId, id);
            if (MetaLine.Match(line) is { Success: true } m)
                nodes[id] = ReadNode(m.Groups[2].Value, m.Groups[3].Value);
            else if (TraceEntry.Match(line) is { Success: true } t)
                entries[id] = (int.Parse(t.Groups[2].Value, CultureInfo.InvariantCulture),
                    new FrameInfo(Unescape(t.Groups[3].Value), Unescape(t.Groups[4].Value), t.Groups[5].Value != "0"));
        }
        // `!lapila.trace = !{!a, !b}`, each `!a = !{!sp, !"name", !"file", i32 hides}`.
        var traced = new Dictionary<int, FrameInfo>();
        foreach (int entry in named)
            if (entries.TryGetValue(entry, out var e))
                traced[e.Subprogram] = e.Info;

        int next = maxId + 1;
        int extraGroup = maxGroup + 1;
        var added = new StringBuilder();
        var chainIds = new Dictionary<string, int>(StringComparer.Ordinal);
        var chains = new List<List<(int Frame, int Line, int Col)>>();
        var frameIds = new Dictionary<int, int>();
        var frameList = new List<FrameInfo>();
        var relocated = new Dictionary<(int Loc, int Chain), int>();
        // A relocated location is written once its own line is read: the location it copies and the scope it gets.
        var relocations = new List<(int Id, int Loc, int Scope)>();
        var bodies = new Dictionary<int, string>();
        var scopes = new Dictionary<(int Scope, int Chain), int>();
        var routineFrames = new Dictionary<string, int>(StringComparer.Ordinal);

        int FrameOf(int sp)
        {
            if (frameIds.TryGetValue(sp, out int f)) return f;
            frameList.Add(traced[sp]);
            return frameIds[sp] = frameList.Count - 1;
        }

        int? SubprogramOf(int scope)
        {
            for (int guard = 0; guard < 4096 && nodes.TryGetValue(scope, out var n); guard++)
            {
                if (n.Kind == NodeKind.Subprogram) return scope;
                if (n.Scope < 0) return null;
                scope = n.Scope;
            }
            return null;
        }

        int? FileOf(int scope)
        {
            for (int guard = 0; guard < 4096 && nodes.TryGetValue(scope, out var n); guard++)
            {
                if (n.File >= 0) return n.File;
                if (n.Scope < 0) return null;
                scope = n.Scope;
            }
            return null;
        }

        // The chain of the call at location `loc`: its traced frames, innermost first, or -1 when it has none.
        int ChainOf(int loc)
        {
            var frames = new List<(int Frame, int Line, int Col)>();
            for (int guard = 0; guard < 4096 && nodes.TryGetValue(loc, out var n) && n.Kind == NodeKind.Location; guard++)
            {
                if (n.Scope >= 0 && SubprogramOf(n.Scope) is { } sp && traced.TryGetValue(sp, out var info))
                {
                    int line = info.HidesPosition ? 0 : n.Line;
                    int col = info.HidesPosition ? 0 : n.Column;
                    frames.Add((FrameOf(sp), line, col));
                }
                if (n.InlinedAt < 0) break;
                loc = n.InlinedAt;
            }
            if (frames.Count == 0) return -1;
            string key = string.Join(";", frames.Select(f => $"{f.Frame},{f.Line},{f.Col}"));
            if (chainIds.TryGetValue(key, out int id)) return id;
            chains.Add(frames);
            return chainIds[key] = chainBase + chains.Count - 1;
        }

        int Relocate(int loc, int chain)
        {
            if (relocated.TryGetValue((loc, chain), out int done)) return done;
            int scope = nodes[loc].Scope;
            if (!scopes.TryGetValue((scope, chain), out int wrapped))
            {
                wrapped = next++;
                int file = FileOf(scope) ?? throw new InvalidOperationException($"the scope !{scope} names no file");
                added.Append(CultureInfo.InvariantCulture,
                    $"!{wrapped} = !DILexicalBlockFile(scope: !{scope}, file: !{file}, discriminator: {DiscriminatorBase + chain})\n");
                scopes[(scope, chain)] = wrapped;
            }
            int id = next++;
            relocations.Add((id, loc, wrapped));
            bodies[loc] = "";
            return relocated[(loc, chain)] = id;
        }

        // Second reading: each line written with its changes.
        bool inBody = false;
        bool usedExtra = false;
        foreach (string line in read())
        {
            string l = line;
            if (l.StartsWith("define ", StringComparison.Ordinal))
            {
                inBody = true;
                var d = DefineLine.Match(l);
                var sp = DefineDbg.Match(l);
                if (d.Success && sp.Success && traced.ContainsKey(int.Parse(sp.Groups[1].Value, CultureInfo.InvariantCulture)))
                    routineFrames[d.Groups[1].Value.Trim('"')] = FrameOf(int.Parse(sp.Groups[1].Value, CultureInfo.InvariantCulture));
                // A definition with no attribute group of its own gets one.
                int paren = l.LastIndexOf(')');
                if (paren >= 0 && !AttrRefs.IsMatch(l[paren..]))
                {
                    int brace = l.LastIndexOf('{');
                    int dbgAt = l.IndexOf(" !dbg ", paren, StringComparison.Ordinal);
                    int at = dbgAt >= 0 ? dbgAt : brace >= 0 ? brace - 1 : l.Length;
                    l = l[..at] + $" #{extraGroup}" + l[at..];
                    usedExtra = true;
                }
            }
            else if (inBody && l.StartsWith('}')) inBody = false;
            else if (inBody && CallLine.IsMatch(l) && !IsIntrinsicCall(l) && DbgRef.Match(l) is { Success: true } dbg)
            {
                int loc = int.Parse(dbg.Groups[1].Value, CultureInfo.InvariantCulture);
                int chain = ChainOf(loc);
                if (chain >= 0)
                {
                    // The call never merges with another in code generation either (a merged call keeps one place).
                    string head = l[..dbg.Index];
                    if (!head.Contains(" nomerge", StringComparison.Ordinal))
                    {
                        var group = Regex.Match(head, @" #\d+$");
                        head = group.Success ? head[..group.Index] + " nomerge" + head[group.Index..] : head + " nomerge";
                    }
                    l = head + $", !dbg !{Relocate(loc, chain)}" + l[(dbg.Index + dbg.Length)..];
                }
            }
            else if (l.StartsWith("attributes #", StringComparison.Ordinal) && AttrGroupLine.Match(l) is { Success: true } a
                     && defineGroups.Contains(int.Parse(a.Groups[1].Value, CultureInfo.InvariantCulture)))
            {
                // Each definition keeps its frame record and makes no tail call, so every call is on the stack with
                // its own return address while it runs.
                string body = Regex.Replace(a.Groups[2].Value, @"\s*""frame-pointer""=""[^""]*""", "");
                body = Regex.Replace(body, @"\s*""disable-tail-calls""=""[^""]*""", "");
                l = $"attributes #{a.Groups[1].Value} = {{{body.TrimEnd()} \"frame-pointer\"=\"all\" \"disable-tail-calls\"=\"true\" }}";
            }
            else if (bodies.Count > 0 && l.StartsWith('!') && MetaLine.Match(l) is { Success: true, Groups: var mg }
                     && mg[2].Value == "DILocation"
                     && bodies.ContainsKey(int.Parse(mg[1].Value, CultureInfo.InvariantCulture)))
                bodies[int.Parse(mg[1].Value, CultureInfo.InvariantCulture)] = mg[3].Value;
            // The table's symbols, declared by the code that reads them, are defined below and in the assembly.
            if (defineConstants
                && (l.StartsWith($"@{ChainsSymbol} = ", StringComparison.Ordinal) || l.StartsWith($"@{FramesSymbol} = ", StringComparison.Ordinal)))
                continue;
            output.Write(l);
            output.Write('\n');
        }
        if (usedExtra) output.Write($"attributes #{extraGroup} = {{ \"frame-pointer\"=\"all\" \"disable-tail-calls\"=\"true\" }}\n");
        // LLVM writes the metadata after the routines, so a location is read after the calls that use it. Any location
        // read earlier is found by one more reading.
        if (bodies.ContainsValue(""))
            foreach (string line in read())
                if (line.StartsWith('!') && MetaLine.Match(line) is { Success: true, Groups: var mg } && mg[2].Value == "DILocation"
                    && bodies.TryGetValue(int.Parse(mg[1].Value, CultureInfo.InvariantCulture), out string? body) && body.Length == 0)
                    bodies[int.Parse(mg[1].Value, CultureInfo.InvariantCulture)] = mg[3].Value;
        foreach (var (id, loc, scope) in relocations)
        {
            string body = Regex.Replace(bodies[loc], @"\bscope: !\d+", $"scope: !{scope}");
            added.Append(CultureInfo.InvariantCulture, $"!{id} = !DILocation({body})\n");
        }

        // The constants: each frame's name and file, the frames, and the chains as (first frame, count) into a list of
        // frame uses. A prior module's rows come first.
        var useRows = new List<FrameUse>(prior?.Uses ?? []);
        var chainRows = new List<(int First, int Count)>(prior?.Chains ?? []);
        foreach (var chain in chains)
        {
            chainRows.Add((useRows.Count, chain.Count));
            foreach (var (frame, line, col) in chain)
                useRows.Add(new FrameUse(frameList[frame].Name, frameList[frame].File, line, col));
        }
        // The routine frames for a fault come after the chains' uses: name and file, line 0.
        var routineUse = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var (symbol, frame) in routineFrames)
        {
            routineUse[symbol] = useRows.Count;
            useRows.Add(new FrameUse(frameList[frame].Name, frameList[frame].File, 0, 0));
        }
        output.Write('\n');
        if (defineConstants)
        {
            var strings = new Dictionary<string, string>(StringComparer.Ordinal);
            string Str(string s)
            {
                if (strings.TryGetValue(s, out var name)) return name;
                name = $"@lapila_trace_s.{strings.Count}";
                byte[] bytes = Encoding.UTF8.GetBytes(s);
                output.Write($"{name} = private unnamed_addr constant [{bytes.Length + 1} x i8] c\"{IrBytes(bytes)}\\00\"\n");
                return strings[s] = name;
            }
            var uses = useRows.Select(u => $"{{ ptr, ptr, i32, i32 }} {{ ptr {Str(u.Name)}, ptr {Str(u.File)}, i32 {u.Line}, i32 {u.Column} }}").ToList();
            var rows = chainRows.Select(c => $"{{ i32, i32 }} {{ i32 {c.First}, i32 {c.Count} }}").ToList();
            output.Write(
                $"@{ChainsSymbol} = hidden constant [{rows.Count} x {{ i32, i32 }}] {(rows.Count == 0 ? "zeroinitializer" : "[" + string.Join(", ", rows) + "]")}\n");
            output.Write(
                $"@{FramesSymbol} = hidden constant [{uses.Count} x {{ ptr, ptr, i32, i32 }}] {(uses.Count == 0 ? "zeroinitializer" : "[" + string.Join(", ", uses) + "]")}\n");
        }
        output.Write(added.ToString());
        return new Annotation("", chainRows.Count, routineUse) { Rows = new TraceRows(chainRows, useRows) };
    }

    /// The fields of a metadata node the chains use.
    private static Node ReadNode(string kind, string body)
    {
        int scope = -1, file = -1, line = 0, column = 0, inlinedAt = -1;
        var seen = new HashSet<string>(StringComparer.Ordinal);
        foreach (Match f in Field.Matches(body))
        {
            string name = f.Groups[1].Value;
            if (!seen.Add(name)) continue;
            string value = f.Groups[2].Value.Trim();
            switch (name)
            {
                case "scope": scope = TryRef(value, out int s) ? s : -1; break;
                case "file": file = TryRef(value, out int fi) ? fi : -1; break;
                case "inlinedAt": inlinedAt = TryRef(value, out int ia) ? ia : -1; break;
                case "line": line = int.TryParse(value, NumberStyles.Integer, CultureInfo.InvariantCulture, out int ln) ? ln : 0; break;
                case "column": column = int.TryParse(value, NumberStyles.Integer, CultureInfo.InvariantCulture, out int cl) ? cl : 0; break;
            }
        }
        NodeKind nodeKind = kind switch
        {
            "DILocation" => NodeKind.Location,
            "DISubprogram" => NodeKind.Subprogram,
            "DILexicalBlock" => NodeKind.LexicalBlock,
            "DILexicalBlockFile" => NodeKind.LexicalBlockFile,
            _ => NodeKind.File
        };
        return new Node(nodeKind, scope, file, line, column, inlinedAt);
    }

    private static bool IsIntrinsicCall(string line)
    {
        int call = line.IndexOf("call ", StringComparison.Ordinal);
        int at = line.IndexOf('@', call);
        int asm = line.IndexOf(" asm ", call, StringComparison.Ordinal);
        if (asm >= 0 && (at < 0 || asm < at)) return true;
        return at >= 0 && line.AsSpan(at).StartsWith("@llvm.");
    }

    private static bool TryRef(string value, out int id)
    {
        id = 0;
        return value.StartsWith('!') && int.TryParse(value.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture, out id);
    }

    /// A metadata string's text: `\HH` escapes back to bytes.
    private static string Unescape(string s)
    {
        if (!s.Contains('\\')) return s;
        var bytes = new List<byte>();
        for (int i = 0; i < s.Length; i++)
        {
            if (s[i] == '\\' && i + 2 < s.Length
                && byte.TryParse(s.AsSpan(i + 1, 2), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out byte b))
            {
                bytes.Add(b);
                i += 2;
            }
            else bytes.AddRange(Encoding.UTF8.GetBytes(s[i].ToString()));
        }
        return Encoding.UTF8.GetString(bytes.ToArray());
    }

    private static string IrBytes(byte[] bytes)
    {
        var sb = new StringBuilder();
        foreach (byte b in bytes)
        {
            if (b is >= 0x20 and < 0x7F && b != '"' && b != '\\') sb.Append((char)b);
            else sb.Append('\\').Append(b.ToString("X2", CultureInfo.InvariantCulture));
        }
        return sb.ToString();
    }

    /// The named metadata entry of one traced routine, for a builder writing its IR: `!{!sp, !"name", !"file", i32 h}`.
    public static string Entry(int subprogram, string name, string file, bool hidesPosition) =>
        $"!{{!{subprogram}, {MetaString(name)}, {MetaString(file)}, i32 {(hidesPosition ? 1 : 0)}}}";

    private static string MetaString(string s) => "!\"" + IrBytes(Encoding.UTF8.GetBytes(s)) + "\"";

    /// The symbol that starts at `from` in an assembly line (after spaces), quotes kept: `"[independent] f(x: S64)"`
    /// for a name with spaces, or null when there is none.
    private static string? Symbol(string t, int from)
    {
        int start = from;
        while (start < t.Length && char.IsWhiteSpace(t[start])) start++;
        int end = SymbolEnd(t, from);
        return end > start ? t[start..end] : null;
    }

    /// Where the symbol that starts at `from` (after spaces) ends.
    private static int SymbolEnd(string t, int from)
    {
        int i = from;
        while (i < t.Length && char.IsWhiteSpace(t[i])) i++;
        if (i < t.Length && t[i] == '"')
        {
            for (i++; i < t.Length && t[i] != '"'; i++)
                if (t[i] == '\\') i++;
            return Math.Min(i + 1, t.Length);
        }
        while (i < t.Length && !char.IsWhiteSpace(t[i]) && t[i] is not (',' or ':')) i++;
        return i;
    }

    // ── Step 2: the assembly ───────────────────────────────────────────────────────────────────────────────────────

    private static readonly Regex LocLine = new(@"^\s*\.loc\s", RegexOptions.Compiled);
    private static readonly Regex LocDiscriminator = new(@"\bdiscriminator (\d+)", RegexOptions.Compiled);

    /// Step 2: the assembly with a label after each traced call and the table at its end. `arch` is the target's
    /// (x86_64), the assembly ELF's.
    /// <param name="tableSymbol">The table's symbol: a library base's is BaseTableSymbol.</param>
    /// <param name="nextTable">The table of a module this one links with, which a walk reads after this one, or null.</param>
    public static string Patch(string asm, string arch, Annotation annotation, string tableSymbol = TableSymbol,
        string? nextTable = null)
    {
        var callMnemonics = arch switch
        {
            "x86_64" => new[] { "call", "callq" },
            "aarch64" => ["bl", "blr", "blraa", "blraaz", "blrab", "blrabz"],
            _ => throw new ArgumentException($"the crash trace's table isn't written for {arch}"),
        };
        var lines = asm.Split('\n');
        var output = new StringBuilder(asm.Length + 65536);
        // Per section, in the order the assembler lays them out: the routines (start, end, frame) and the calls.
        var routines = new Dictionary<string, List<(string Start, string End, int Frame)>>(StringComparer.Ordinal);
        var sites = new Dictionary<string, List<(string Label, int Chain)>>(StringComparer.Ordinal);
        var sectionOrder = new List<string>();
        var functions = new HashSet<string>(StringComparer.Ordinal);
        var starts = new Dictionary<string, string>(StringComparer.Ordinal);
        string section = ".text";
        int discriminator = 0, labels = 0;
        bool inAsm = false;

        void Use(string s)
        {
            if (!routines.ContainsKey(s))
            {
                routines[s] = [];
                sites[s] = [];
                sectionOrder.Add(s);
            }
        }

        foreach (string raw in lines)
        {
            output.Append(raw).Append('\n');
            string line = raw.TrimEnd('\r');
            string t = line.TrimStart();
            if (t.Length == 0) continue;
            // Inline assembly is the program's own: its calls aren't the builder's.
            if (t is "#APP" or "//APP" or "@APP") { inAsm = true; continue; }
            if (t is "#NO_APP" or "//NO_APP" or "@NO_APP") { inAsm = false; continue; }
            if (inAsm) continue;
            if (t.StartsWith(".text", StringComparison.Ordinal) && (t.Length == 5 || char.IsWhiteSpace(t[5]))) { section = ".text"; continue; }
            if (t.StartsWith(".section", StringComparison.Ordinal) && t.Length > 8 && char.IsWhiteSpace(t[8]))
            {
                section = t[8..].Trim();
                if (section.StartsWith(".text,", StringComparison.Ordinal) && !section.Contains("comdat", StringComparison.Ordinal)
                    && !section.Contains('G'))
                    section = ".text";
                continue;
            }
            if (t is ".data" or ".bss" || t.StartsWith(".data ", StringComparison.Ordinal)) { section = t; continue; }
            if (LocLine.IsMatch(line))
            {
                var d = LocDiscriminator.Match(line);
                discriminator = d.Success ? int.Parse(d.Groups[1].Value, CultureInfo.InvariantCulture) : 0;
                continue;
            }
            if (t.StartsWith(".type", StringComparison.Ordinal) && t.EndsWith(",@function", StringComparison.Ordinal))
            {
                functions.Add(Symbol(t, 5) ?? "");
                continue;
            }
            string? head = line.StartsWith(' ') || line.StartsWith('\t') ? null : Symbol(t, 0);
            if (head is not null && t.Length > SymbolEnd(t, 0) && t[SymbolEnd(t, 0)] == ':' && functions.Contains(head))
            {
                string name = head;
                string start = $".Ltetrb{labels++}";
                output.Append(start).Append(":\n");
                starts[name] = start;
                discriminator = 0;
                continue;
            }
            if (t.StartsWith(".size", StringComparison.Ordinal) && Symbol(t, 5) is { } sized && starts.TryGetValue(sized, out var begin)
                && Regex.Match(t[SymbolEnd(t, 5)..], @"^,\s*(\.Lfunc_end\d+)-") is { Success: true } size)
            {
                Use(section);
                int frame = annotation.RoutineFrames.TryGetValue(sized.Trim('"'), out int f) ? f : -1;
                routines[section].Add((begin, size.Groups[1].Value, frame));
                continue;
            }
            if (discriminator < DiscriminatorBase || discriminator - DiscriminatorBase >= annotation.Chains) continue;
            if (line.Length < 2 || line[0] != '\t') continue;
            int tab = t.IndexOfAny([' ', '\t']);
            string mnemonic = tab < 0 ? t : t[..tab];
            if (!callMnemonics.Contains(mnemonic)) continue;
            Use(section);
            string label = $".Ltetr{labels++}";
            output.Append(label).Append(":\n");
            sites[section].Add((label, discriminator - DiscriminatorBase));
        }

        // The table: the groups (one per section), then each group's routines and calls.
        var groups = sectionOrder.Where(s => routines[s].Count > 0 || sites[s].Count > 0).ToList();
        output.Append("\t.section\t.rodata.lapila_trace,\"a\",@progbits\n");
        output.Append("\t.p2align\t3\n");
        output.Append($"\t.globl\t{tableSymbol}\n\t.hidden\t{tableSymbol}\n\t.type\t{tableSymbol},@object\n");
        output.Append($"{tableSymbol}:\n");
        // The second word names the next table (an offset from itself), or is 0 when there is none.
        output.Append(CultureInfo.InvariantCulture, $"\t.long\t{groups.Count}\n\t.long\t{(nextTable is null ? "0" : nextTable + "-.")}\n");
        for (int g = 0; g < groups.Count; g++)
        {
            string s = groups[g];
            output.Append(CultureInfo.InvariantCulture, $"\t.long\t{routines[s].Count}\n\t.long\t{sites[s].Count}\n");
            output.Append(CultureInfo.InvariantCulture, $"\t.long\t.Ltetrf{g}-.\n\t.long\t.Ltetrs{g}-.\n");
        }
        for (int g = 0; g < groups.Count; g++)
        {
            string s = groups[g];
            output.Append(CultureInfo.InvariantCulture, $".Ltetrf{g}:\n");
            foreach (var (start, end, frame) in routines[s])
                output.Append(CultureInfo.InvariantCulture, $"\t.long\t{start}-.\n\t.long\t{end}-.\n\t.long\t{frame}\n\t.long\t0\n");
            output.Append(CultureInfo.InvariantCulture, $".Ltetrs{g}:\n");
            foreach (var (label, chain) in sites[s])
                output.Append(CultureInfo.InvariantCulture, $"\t.long\t{label}-.\n\t.long\t{chain}\n");
        }
        output.Append($"\t.size\t{tableSymbol}, .-{tableSymbol}\n");
        return output.ToString();
    }
}
