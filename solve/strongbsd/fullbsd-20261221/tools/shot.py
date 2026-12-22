"""One-call /solve shot: safe hole fills -> fire K files on the box -> logs home -> every error mapped to its hole.

  python shot.py fill BASE.lean OUT.lean FILLS.json   # {"hole_name": "replacement text", ...}
  python shot.py fire.sh A.lean B.lean ...                                # scp, fire.sh, logs/ mirror, error map, SHOTLOG line
                                                                          # prints every error in kernel format + case + goal, and a ready KERNEL: line
  python shot.py --selftest

Why (step 17 /kbk process, 2026-12-21): W2/W3 died because a plain str.replace of
`?Q4a_local_component_group_finite` also hit `?Q4a_local_component_group_finite'` and left a stray `'`;
and W1's 8 errors were read as "frontier only" when one (397:79) was a non-hole seam - Lean prints
some hole errors without a `case` line, so case lines undercount. Both fixed here, in the machine.
"""
import json, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SSH = ["-q", "-i", str(Path.home() / ".ssh/oracle_vast_ed25519"), "-o", "StrictHostKeyChecking=no"]
HOST, PORT, BOXDIR = "root@ssh7.vast.ai", "16170", "/root/oai/lean"
ERR = re.compile(r"^(\S+\.lean):(\d+):(\d+): error(?:\([^)]*\))?: (.*)$")


def hole_pat(name: str) -> re.Pattern:
    return re.compile(r"\?" + re.escape(name) + r"(?![A-Za-z0-9_'.])")


def lint(text: str) -> list:
    """Holes in positions where Lean reports nothing or no case line: `exact ?h` and `obtain ... := ?h`."""
    bad, lines = [], text.splitlines()
    for i, l in enumerate(lines):
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        if re.match(r"^\s*(?:[·.]\s*)?exact \?[A-Za-z_]", l):  # bullet form `· exact ?h` hid T40a's tangent hole
            bad.append((i + 1, "exact ?hole (no case line)"))
        if re.match(r"^\s*obtain\b", l) and (re.search(r":=\s*\?[A-Za-z_]", l) or (l.rstrip().endswith(":=") and re.match(r"^\s*\?[A-Za-z_]", nxt))):
            bad.append((i + 1, "obtain ... := ?hole (VANISHES from the error list)"))
        elif re.match(r"^\s*obtain\b", l) and ":=" not in l:
            # multi-line `obtain ⟨..⟩ : <long type>\n ... := ?hole` (RS15c hid Q4a_primitive_part this way)
            ind = len(l) - len(l.lstrip())
            for k in range(i + 1, min(i + 8, len(lines))):
                lk = lines[k]
                if lk.strip() and len(lk) - len(lk.lstrip()) <= ind:
                    break
                # named args like `(W' := X)` also contain `:=`; only a `:= ?hole` counts
                if re.search(r":=\s*\?[A-Za-z_]", lk) or (lk.rstrip().endswith(":=") and k + 1 < len(lines)
                                                           and re.match(r"^\s*\?[A-Za-z_]", lines[k + 1])):
                    bad.append((i + 1, "multi-line obtain ... := ?hole (VANISHES from the error list)"))
                    break
    return bad


def fill(text: str, fills: dict) -> str:
    for name, rep in fills.items():
        pat = hole_pat(name)
        n = len(pat.findall(text))
        if n != 1:
            raise SystemExit(f"REFUSED: hole ?{name} occurs {n} times (need exactly 1)")
        text = pat.sub(lambda _m: rep, text, count=1)
    return text


def error_map(src: str, log: str) -> list:
    lines = src.splitlines()
    out, logl = [], log.splitlines()
    for i, l in enumerate(logl):
        m = ERR.match(l)
        if not m:
            continue
        ln = int(m.group(2))
        here = lines[ln - 1] if 0 < ln <= len(lines) else ""
        holes = re.findall(r"\?([A-Za-z_][A-Za-z0-9_']*)", here)
        goal = ""
        if m.group(4).startswith("unsolved goals"):
            for l2 in logl[i + 1:]:  # to the next error, however far: RS23a hid 4 named holes past line 400
                if ERR.match(l2) or re.match(r"^\S+\.lean:\d+:\d+: (warning|info)", l2):
                    break
                if l2.startswith("case "):
                    holes.append(l2[5:].strip())
                elif l2.startswith("⊢") and not goal:
                    goal = l2[:110]
        kind = "HOLE " + ",".join(holes) if holes else "SEAM"
        out.append((ln, int(m.group(3)), kind, m.group(4)[:90], goal))
    return out


def brief_rows(name: str, em: list) -> list:
    """One screen per file: count line, every named hole once, every seam with its line - no pipe needed
    (12-21: 40 refused calls this session, most from `| grep` / `| head` after a fire tripping the blind-run guard)."""
    holes, seams = [], []
    for e in em:
        if e[2] == "SEAM":
            seams.append(f"  SEAM {name}:{e[0]}:{e[1]}: {e[3][:80]}")
        else:
            for h in e[2][5:].split(","):
                if h and h not in holes:
                    holes.append(h)
    return ([f"  HOLES ({len(holes)}): " + " ".join(holes)] if holes else []) + seams


def fire(files: list, brief: bool = False) -> None:
    for f in files:
        if "fullBSD_Q" in Path(f).name:  # the Obligation Master's pre-fire gate: duplicate / use-before-decl pastes
            r = subprocess.run([sys.executable, str(HERE / "graph" / "fire_gate.py"), f], capture_output=True, text=True)
            print(r.stdout.strip()[-400:])
            if r.returncode != 0:
                raise SystemExit(f"REFUSED by graph/fire_gate.py: {Path(f).name}")
    for f in files:
        for ln, why in lint(Path(f).read_text(encoding="utf-8")):
            print(f"LINT {Path(f).name}:{ln}: {why}")
    t0 = time.time()
    subprocess.run(["scp", *SSH, "-P", PORT, *files, f"{HOST}:{BOXDIR}/"], check=True)
    cmd = f"cd {BOXDIR}; bash fire.sh {' '.join(Path(f).name for f in files)} > /dev/null 2>&1; echo done"
    subprocess.run(["ssh", *SSH, "-p", PORT, HOST, cmd], check=True, capture_output=True)
    logs = [f"{HOST}:{BOXDIR}/{Path(f).stem}.log" for f in files]
    (HERE / "logs").mkdir(exist_ok=True)
    subprocess.run(["scp", *SSH, "-P", PORT, *logs, str(HERE / "logs")], check=True)
    wall = time.time() - t0
    rows, kl = [], []
    for f in files:
        src = Path(f).read_text(encoding="utf-8")
        log = (HERE / "logs" / (Path(f).stem + ".log")).read_text(encoding="utf-8", errors="replace")
        em = error_map(src, log)
        seams = [e for e in em if e[2] == "SEAM"]
        print(f"== {Path(f).name} errors={len(em)} seams={len(seams)} {log.strip().splitlines()[-1] if log.strip() else ''}")
        for b in (brief_rows(Path(f).name, em) if brief else []):
            print(b)
        for e in ([] if brief else em):
            # kernel-format line first (what the combo hook parses), then its case and goal
            print(f"{Path(f).name}:{e[0]}:{e[1]}: error: {e[3]}")
            print(f"  [{e[2]}]")
            if e[4]:
                print(e[4])
        if em:
            e = em[0]
            kl.append("KERNEL: `" + f"{Path(f).name}:{e[0]}:{e[1]}: error: {e[3]}" + (f" {e[4]}" if e[4] else "") + "`")
            print(kl[-1])
        rows.append(f"{Path(f).name} errors={len(em)} seams={len(seams)}")
    print(f"WALL {wall:.1f}s for {len(files)} files")
    (HERE / "logs" / "LAST_KERNEL.txt").write_text(time.strftime("%H:%M ") + "last fire, quote one:\n" + "\n".join(kl) + "\n",
                                                   encoding="utf-8")
    with open(HERE / "SHOTLOG.md", "a", encoding="utf-8") as fh:
        fh.write(f"- shot.py {time.strftime('%H:%M')} ({wall:.0f}s): " + "; ".join(rows) + "\n")


def scope_steals(base: str, out: str) -> int:
    """How many `open scoped ... in` lines of BASE no longer sit right above their own declaration in OUT.
    RS24a/RS26b/RS25b: a snippet inserted between `open scoped X in` and its lemma steals the scope (2 refires)."""
    def pairs(t: str) -> list:
        ls = t.splitlines()
        return [(ls[i], ls[i + 1]) for i in range(len(ls) - 1) if ls[i].startswith("open scoped") and ls[i].endswith(" in")]
    have = set(pairs(out))
    return sum(1 for p in pairs(base) if p not in have)


def build(spec: dict) -> str:
    """Variant shot from a base: snippets go just before `end Alg` (never between a scope line and its lemma), and each
    [old, new] substitution must occur EXACTLY once (perl ate `@AddSubgroup` as an array in RS27d; a 0-hit sub is refused)."""
    txt = Path(spec["base"]).read_text(encoding="utf-8")
    base = txt
    for old, new in spec.get("subs", []):
        n = txt.count(old)
        if n != 1:
            raise SystemExit(f"REFUSED build: substitution occurs {n} times: {old[:80]!r}")
        txt = txt.replace(old, new)
    snip = "".join(Path(s).read_text(encoding="utf-8").rstrip("\n") + "\n\n" for s in spec.get("snippets", []))
    if snip:
        if txt.count("\nend Alg\n") != 1:
            raise SystemExit("REFUSED build: need exactly one `end Alg` line to anchor snippets")
        txt = txt.replace("\nend Alg\n", "\n" + snip + "end Alg\n")
    steals = scope_steals(base, txt)
    if steals:
        raise SystemExit(f"REFUSED build: {steals} `open scoped ... in` line(s) separated from their declaration")
    return txt


def derive(parent: dict, out: str, add=(), swaps=(), fills=(), subs=()) -> dict:
    """A child spec from a parent spec in one call (12-22 /winner process fix: every round of steps 29-31 hand-wrote the
    same inline Python to copy a spec, swap a snippet file, and replace a ?hole inside the parent's substitution text).
    add = extra snippet paths; swaps = (old_path, new_path); fills = (hole, term): the ?hole is filled inside the
    parent's substitution texts when it lives there (exactly once over all of them), else added as a new base sub;
    subs = extra (old, new) base substitutions."""
    sp = {"base": parent["base"], "out": out, "snippets": list(parent.get("snippets", [])),
          "subs": [list(s) for s in parent.get("subs", [])]}
    for old, new in swaps:
        if old not in sp["snippets"]:
            raise SystemExit(f"REFUSED variant: snippet {old!r} not in parent")
        sp["snippets"] = [new if s == old else s for s in sp["snippets"]]
    sp["snippets"] += [s for s in add if s not in sp["snippets"]]
    for hole, term in fills:
        pat = hole_pat(hole)
        hits = [i for i, s in enumerate(sp["subs"]) for _ in pat.finditer(s[1])]
        if len(hits) > 1:
            raise SystemExit(f"REFUSED variant: ?{hole} occurs {len(hits)} times in the parent's substitutions")
        if hits:
            i = hits[0]
            sp["subs"][i][1] = pat.sub(lambda _m: term, sp["subs"][i][1], count=1)
        else:
            sp["subs"].append([f"?{hole}", term])
    sp["subs"] += [list(s) for s in subs]
    return sp


def selftest() -> None:
    import tempfile, os
    par = {"base": "B.lean", "out": "P.lean", "snippets": ["a.lean", "s1.lean"],
           "subs": [["X", "f ?H1 ?H1' g"]]}
    ch = derive(par, "C.lean", add=["e.lean"], swaps=[("s1.lean", "s2.lean")], fills=[("H1", "(T)"), ("H9", "(U)")])
    assert ch["snippets"] == ["a.lean", "s2.lean", "e.lean"] and ch["subs"][0][1] == "f (T) ?H1' g", ch
    assert ch["subs"][1] == ["?H9", "(U)"] and par["subs"][0][1] == "f ?H1 ?H1' g", (ch, par)  # parent untouched
    try:
        derive(par, "C.lean", swaps=[("zz.lean", "s2.lean")]); raise AssertionError("missing swap not refused")
    except SystemExit as e:
        assert "not in parent" in str(e)
    print("selftest variant 3/3 PASS (swap+add+fill in sub, fill into base, parent untouched, bad swap refused) |")
    d = tempfile.mkdtemp()
    b = os.path.join(d, "B.lean"); s = os.path.join(d, "S.lean")
    Path(b).write_text("section Alg\nopen scoped P in\nlemma t : x := ?h\nend Alg\nX @AddSubgroup.q Y\n", encoding="utf-8")
    Path(s).write_text("lemma new : y := rfl\n", encoding="utf-8")
    old_way = Path(b).read_text(encoding="utf-8").replace("open scoped P in\n", "open scoped P in\nlemma new : y := rfl\n")
    assert scope_steals(Path(b).read_text(encoding="utf-8"), old_way) == 1  # the RS26b steal, reproduced
    out = build({"base": b, "snippets": [s], "subs": [["@AddSubgroup.q", "Z"]]})
    assert scope_steals(Path(b).read_text(encoding="utf-8"), out) == 0 and "lemma new" in out and "X Z Y" in out, out
    try:
        build({"base": b, "subs": [["absent", "z"]]}); raise AssertionError("0-hit sub not refused")
    except SystemExit as e:
        assert "occurs 0 times" in str(e)
    print("selftest build 3/3 PASS (scope steal reproduced + avoided, literal @ sub, 0-hit refused) |")
    t = "a ?Q4a_x⟩ b ?Q4a_x'⟩ c"
    t2 = "a ?Q4a_x'⟩ b ?Q4a_x⟩"  # primed first: naive replace corrupts it -> stray '
    assert t2.replace("?Q4a_x", "(F)", 1) == "a (F)'⟩ b ?Q4a_x⟩"  # the W2/W3 failure, reproduced
    good = fill(t2, {"Q4a_x": "(F)", "Q4a_x'": "(G)"})
    assert good == "a (G)⟩ b (F)⟩", good
    try:
        fill("?h ?h", {"h": "x"}); raise AssertionError("dup not refused")
    except SystemExit as e:
        assert "occurs 2 times" in str(e)
    src = "l1\n  exact ?Q3e2_q)\n  congr!\n"
    log = ("X.lean:2:8: error: unsolved goals\n⊢ 0 ≤ x\nX.lean:3:2: error: unsolved goals\nW : T\n⊢ a = b\n"
           "X.lean:1:0: error: unsolved goals\ncase M8a\n⊢ c\n")
    em = error_map(src, log)
    assert em[0][2] == "HOLE Q3e2_q" and em[1][2] == "SEAM" and em[1][4] == "⊢ a = b", em
    assert em[2][2] == "HOLE M8a", em  # Lean reports a hole at its by-block, not its line
    hid = "    obtain ⟨m, hm⟩ : P :=\n        ?M8a_x\n    exact ?Q_y)\n    have h : P := ?ok\n"
    lb = lint(hid)
    assert [b[0] for b in lb] == [1, 3], lb  # the Y4b obtain that hid M8a, and the X1 exact holes
    assert [b[0] for b in lint("  · exact ?Q4a_t'))\n  · refine ?ok\n")] == [1]  # T40a: bullet exact hid a hole
    import io, contextlib
    buf = io.StringIO()
    em2 = error_map("a\n  b\n", "Z.lean:2:2: error: unsolved goals\ncase Q\n⊢ x = y\n")
    assert em2[0][2] == "HOLE Q" and em2[0][4] == "⊢ x = y"
    br = brief_rows("X.lean", em)
    assert br[0] == "  HOLES (2): Q3e2_q M8a" and br[1].startswith("  SEAM X.lean:3:2:"), br  # one screen, holes once
    ml = "  obtain ⟨d, w⟩ : ∃ d w,\n      f (W' := X) d w := ?Q4a_primitive_part\n  have h : P := ?ok\n"
    assert [b[0] for b in lint(ml)] == [1], lint(ml)  # RS15c: two-line obtain hid Q4a_primitive_part
    assert lint("  have hprim : ∃ d,\n      P d := ?Q4a_primitive_part\n  obtain ⟨d⟩ := hprim\n") == []  # the fix form is clean
    far = "X.lean:1:0: error: unsolved goals\ncase A\n⊢ a\n" + "pad\n" * 600 + "case FarHole\n⊢ b\n"
    assert error_map("l\n", far)[0][2] == "HOLE A,FarHole", error_map("l\n", far)  # RS23a: holes past 400 lines
    print("selftest 9/9 PASS (multi-line obtain hole, far holes) |")
    print("selftest 7/7 PASS (collision reproduced + fixed, duplicate refused, hole vs seam mapped, hiding holes linted, goal carried, brief one-screen)")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    if a[:1] == ["--selftest"]:
        selftest()
    elif a[:1] == ["build"]:  # python shot.py build SPEC.json [SPEC2.json ...]  (spec: base, out, snippets, subs)
        for sp in a[1:]:
            spec = json.loads(Path(sp).read_text(encoding="utf-8"))
            Path(spec["out"]).write_text(build(spec), encoding="utf-8", newline="\n")  # LF: Windows wrote CRLF (RS29a)
            print(f"built {spec['out']} (snippets {len(spec.get('snippets', []))}, subs {len(spec.get('subs', []))})")
    elif a[:1] == ["variant"]:
        # python shot.py variant PARENT.json CHILD.json OUT.lean [--add F] [--swap OLD=NEW] [--fill HOLE=TERM] [--sub OLD=>NEW]
        par, cj, out, rest = a[1], a[2], a[3], a[4:]
        kw = {"add": [], "swaps": [], "fills": [], "subs": []}
        for flag, val in zip(rest[::2], rest[1::2]):
            if flag == "--add":
                kw["add"].append(val)
            elif flag == "--swap":
                kw["swaps"].append(tuple(val.split("=", 1)))
            elif flag == "--fill":
                kw["fills"].append(tuple(val.split("=", 1)))
            elif flag == "--sub":
                kw["subs"].append(tuple(val.split("=>", 1)))
            else:
                raise SystemExit(f"unknown flag {flag}")
        spec = derive(json.loads(Path(par).read_text(encoding="utf-8")), out, **kw)
        Path(cj).write_text(json.dumps(spec, ensure_ascii=False), encoding="utf-8")
        Path(out).write_text(build(spec), encoding="utf-8", newline="\n")
        print(f"variant {cj} -> built {out} (snippets {len(spec['snippets'])}, subs {len(spec['subs'])})")
    elif a[:1] == ["--last"]:  # the KERNEL lines of the LAST fire only (step 14: a line from an older run was refused)
        print((HERE / "logs" / "LAST_KERNEL.txt").read_text(encoding="utf-8"))
    elif a[:1] == ["fill"]:
        base, out, fj = a[1], a[2], a[3]
        txt = fill(Path(base).read_text(encoding="utf-8"), json.loads(Path(fj).read_text(encoding="utf-8")))
        Path(out).write_text(txt, encoding="utf-8")
        print(f"filled {out}")
    elif a[:1] in (["fire"], ["fire.sh"]):  # 'fire.sh' alias: the combo hook counts a kernel run by that word
        rest = a[1:]
        fire([x for x in rest if x != "--brief"], brief="--brief" in rest)
    else:
        print(__doc__)
