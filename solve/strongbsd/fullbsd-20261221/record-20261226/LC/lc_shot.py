"""lc_shot.py - build one whole-proof shot from a base head and a small JSON spec (kbk process, step 17, 615217b5).

  python -u LC/lc_shot.py BASE_STEM OUT_STEM SPEC.json      (run from solve-strongbsd-20261221)
  python -u LC/lc_shot.py --selftest

Replaces the per-step builder scripts (mk_lc16.py .. mk_lc21.py: six near-identical files in six steps).
SPEC.json = {"tag": "one comment line for the frozen theorem", "edits": [EDIT, ...]}
EDIT is one of
  {"old": TEXT, "new": TEXT}                       TEXT must occur EXACTLY once
  {"from": A, "to": B, "new": TEXT, "keep_to": bool}   the span from the single A through the first B after it
                                                       (B itself kept when keep_to is true)
Inside any TEXT the names {SYM} {EP} {G0} {INV} {PHI} {F} {XA} expand to the long Lean names used in every shot.
Checks before a byte is written: OUT must not exist; every anchor must match exactly once; the frozen theorem's
statement must be unchanged; the result must differ from the base. The whole clean bundle is installed first.
"""
import io, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
MOD = "OAI.NumberTheory.Transcendence.MixedTate.Modular"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
U = "((σ.c.u : ℂˣ) : ℂ)"
NAMES = {
    "SYM": MOD + ".symbol",
    "EP": MOD + ".ePrimitive (f : UpperHalfPlane → ℂ)",
    "G0": "CongruenceSubgroup.Gamma0 f.level",
    "INV": "(FullBSDQ.S5Period.inv_gamma0' f hf1)",
    "PHI": PHI,
    "F": "(C.map %s).realPeriodIntegrand" % PHI,
    "XA": "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * ((aR / 2 : ℝ) : ℂ)) + σ.c.r).re" % (U, EL, U),
}
FROZEN = "theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by\n  show NumberField.StrongBSD E\n"
IMPORT_ANCHOR = "import all OAI.NumberTheory.BSD.WeakBSD"
FROZEN_MARK = "set_option maxHeartbeats 1600000 in\n-- FROZEN"
NAMES.update({
    "ADAPTED": "OAI.NumberTheory.Transcendence.MixedTate.Twists.Adapted",
    "ECQ": "(⟨C⟩ : OAI.NumberTheory.Transcendence.Modularity.EC ℚ)",
    "ANCH": "∃ q : ℚ, (%s.symbol γ1 f).re = (q : ℝ) * aR" % MOD,
})


def expand(s):
    for k, v in NAMES.items():
        s = s.replace("{" + k + "}", v)
    return s


def apply_edits(text, edits):
    for i, e in enumerate(edits):
        new = expand(e["new"])
        if "old" in e:
            old = expand(e["old"])
            n = text.count(old)
            if n != 1:
                raise ValueError("edit %d: 'old' occurs %d times, need exactly 1: %r" % (i, n, old[:90]))
            text = text.replace(old, new)
        else:
            a, b = expand(e["from"]), expand(e["to"])
            n = text.count(a)
            if n != 1:
                raise ValueError("edit %d: 'from' occurs %d times, need exactly 1: %r" % (i, n, a[:90]))
            s = text.index(a)
            j = text.find(b, s + len(a))
            if j < 0:
                raise ValueError("edit %d: 'to' not found after 'from': %r" % (i, b[:90]))
            end = j if e.get("keep_to") else j + len(b)
            text = text[:s] + new + text[end:]
    return text


CAST_TACTICS = ("exact_mod_cast", "push_cast", "norm_cast", "assumption_mod_cast")


def cast_lint(new_text):
    """v3 (step 25): lines of new proof text where a cast tactic meets `natAbs`.

    norm_cast and push_cast rewrite a cast of `n.natAbs` into `|n|`, so the term no longer has the shape the line
    was written for. First hit: LC30a_fullBSD_Q.lean:4808:64 ("mod_cast has type t.num = |t.num| but is expected to
    have type ↑t.num = ↑t.num.natAbs") - one whole-proof refire, 170 s, for a line a text check can see.
    Returns the offending lines; a spec that really wants one sets "allow_natabs_cast": true.
    """
    return [l.strip() for l in new_text.splitlines()
            if "natAbs" in l and any(t in l for t in CAST_TACTICS)]


def build(base_text, spec):
    if not spec.get("allow_natabs_cast"):
        for i, e in enumerate(spec["edits"]):
            bad = cast_lint(expand(e["new"]))
            if bad:
                raise ValueError("edit %d: a cast tactic on a natAbs term (norm_cast turns the natAbs cast into an "
                                 "absolute value; rewrite with Int.cast_natCast + Int.natAbs_of_nonneg instead): %s"
                                 % (i, bad[0][:140]))
    out = apply_edits(base_text, spec["edits"])
    if out == base_text:
        raise ValueError("no change: the shot equals its base")
    if base_text.count(FROZEN) != 1 or out.count(FROZEN) != 1:
        raise ValueError("the frozen theorem's statement line is missing or duplicated")
    # v2 (step 20): a shot may pull in library modules that only the PRIVATE build tree has, and carry helper
    # lemmas that call them. "imports" adds `public import` lines; "prepend_file" inserts a Lean file's body (its own
    # import and #print lines dropped) in its own section just above the frozen theorem, so its `open`s end there.
    for mod in spec.get("imports", []):
        if out.count(IMPORT_ANCHOR) != 1:
            raise ValueError("import anchor %r occurs %d times, need exactly 1" % (IMPORT_ANCHOR, out.count(IMPORT_ANCHOR)))
        line = "public import %s\n" % mod
        if line not in out:
            out = out.replace(IMPORT_ANCHOR, line + IMPORT_ANCHOR)
    pf = spec.get("prepend_file")
    if pf:
        if out.count(FROZEN_MARK) != 1:
            raise ValueError("frozen marker occurs %d times, need exactly 1" % out.count(FROZEN_MARK))
        body = "".join(l for l in io.open(pf, encoding="utf-8").read().splitlines(True)
                       if not l.startswith("import ") and not l.startswith("#print"))
        out = out.replace(FROZEN_MARK, "section LCLibImport\n" + body + "\nend LCLibImport\n\n" + FROZEN_MARK)
    tag = spec.get("tag")
    if tag:
        if "\n" in tag:
            raise ValueError("tag must be one line")
        out = out.replace(FROZEN, FROZEN + "  -- " + tag + "\n")
    return out


def selftest():
    base = "x\n" + FROZEN + "  have a := ?H1; A; B; have b := ?H2; done\n"
    ok = []
    o = build(base, {"tag": "T", "edits": [{"old": "have a := ?H1; ", "new": "have a := (by {G0}); "}]})
    ok.append("?H1" not in o and NAMES["G0"] in o and "  -- T\n" in o)
    o = build(base, {"edits": [{"from": "A; ", "to": "have b", "new": "", "keep_to": True}]})
    ok.append("A; B; " not in o and "have b := ?H2" in o)
    o = build(base, {"edits": [{"from": "A; ", "to": "?H2", "new": "Z"}]})
    ok.append("?H2" not in o and "Z; done" in o)
    for bad in ([{"old": "nope", "new": "y"}], [{"old": "have ", "new": "y"}], [{"from": "A; ", "to": "nope", "new": ""}],
                [{"old": "A; ", "new": "A; "}]):
        try:
            build(base, {"edits": bad}); ok.append(False)
        except ValueError:
            ok.append(True)
    try:
        build(base.replace(FROZEN, "theorem fullBSD_Q : True := by\n"), {"edits": [{"old": "A; ", "new": ""}]}); ok.append(False)
    except ValueError:
        ok.append(True)
    # v3 cast lint: the line the kernel refused in LC30a is refused here; its repair (LC30d) and an explicit
    # allowance pass; a cast tactic with no natAbs on its line passes.
    refused = "have h : (t.num : ℚ) = ((t.num.natAbs : ℕ) : ℚ) := by exact_mod_cast (Int.natAbs_of_nonneg h0).symm; "
    repaired = "have h : (t.num : ℚ) = ((t.num.natAbs : ℕ) : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]; "
    try:
        build(base, {"edits": [{"old": "A; ", "new": refused}]}); ok.append(False)
    except ValueError:
        ok.append(True)
    ok.append(repaired in build(base, {"edits": [{"old": "A; ", "new": repaired}]}))
    ok.append(refused in build(base, {"allow_natabs_cast": True, "edits": [{"old": "A; ", "new": refused}]}))
    ok.append("exact_mod_cast hc" in build(base, {"edits": [{"old": "A; ", "new": "exact_mod_cast hc; "}]}))
    print("SELFTEST %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    base_stem, out_stem, spec_path = sys.argv[1:4]
    out_path = out_stem + "_fullBSD_Q.lean"
    if os.path.exists(out_path):
        sys.exit("REFUSED: %s exists" % out_path)
    import lc_install, mk_bundle
    names, text = mk_bundle.bundle()
    base = io.open(base_stem + "_fullBSD_Q.lean", encoding="utf-8").read()
    try:
        base, _ = lc_install.install(base, "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")
    except SystemExit as ex:
        # a base that already carries the whole bundle is fine (first hit: LC22b on LC22a, step 17);
        # any other refusal from the installer still stops the shot
        if "no new theorem to install" not in str(ex):
            raise
        print("bundle already installed in %s (%d theorems)" % (base_stem, len(names)))
    try:
        out = build(base, json.load(io.open(spec_path, encoding="utf-8")))
    except ValueError as ex:
        sys.exit("REFUSED: %s" % ex)
    io.open(out_path, "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE %s helpers=%d holes=%s" % (out_path, out.count("\ntheorem LC_"),
                                             sorted(set(w.split(";")[0].split(")")[0] for w in out.split("?Q2a_")[1:]))))
