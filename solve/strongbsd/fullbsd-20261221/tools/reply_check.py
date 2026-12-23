"""Pre-reply check for a /solve step: count the ideas the combo gate will count, and match TESTED lines to them.

  python reply_check.py DRAFT.md --door thinkbigger     # prints IDEAS n, TESTED lines, and what the gate would refuse
  python reply_check.py --selftest

Why (step 25 /kbk process, 2026-12-21): step 18 (/thinkbigger) was refused THREE times. The gate's idea_list
(oracle/tools/combo.py) counts every bullet of 14+ characters under the door's heading as an idea, and every TESTED file
may be used once per step. My reply put a 4-bullet sub-list under idea 1 and re-used RS31b/RS31c across replies, so
3 TESTED lines met 7 counted ideas. This calls the gate's own idea_list on the draft BEFORE it is sent.
"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "oracle" / "tools"))
import combo  # noqa: E402  (the gate itself - never a re-implementation)


def check(draft: str, door: str) -> dict:
    ideas = combo.idea_list(door, draft)
    tested, files = {}, []
    for m in combo.TESTED_LINE.finditer(draft):
        f = combo._FILE_TOK.findall(m.group(2))
        tested[int(m.group(1))] = f[0] if f else None
        files += f[:1]
    dup = sorted({f for f in files if files.count(f) > 1})
    missing = [k for k in range(1, len(ideas) + 1) if k not in tested]
    head = combo.POSTED.get(door)
    no_head = bool(head) and not re.search(r"(?m)^\W*" + re.escape(head) + r"\b", draft)
    handoff = combo.handoff_gap(draft)
    return {"ideas": ideas, "tested": tested, "missing": missing, "dup_files": dup,
            "no_heading": head if no_head else None, "handoff": handoff}


def kernel_quote_ok(draft: str, logs: str) -> tuple[bool, str]:
    """The KERNEL line must quote a file:line:col that the kernel actually printed (step-5 refusal, /solve 4)."""
    m = re.search(r"KERNEL:\s*`?([^\s`]+\.lean:\d+:\d+)", draft)
    if not m:
        return (False, "no KERNEL: file.lean:line:col line in the draft")
    return (m.group(1) in logs, m.group(1))


def selftest() -> None:
    # the step-18 failure, reproduced: a bullet sub-list under the heading inflates the idea count
    bad = ("# THINK BIGGER\n\n1. **Good reduction in full.** The argument:\n"
           "   - Clear denominators with exist_integer_multiples_of_finite.\n   - Take the primitive factor here now.\n"
           "   - The reduced point is nonzero and lies on a cubic.\n   - smooth_of_good then gives smoothness.\n"
           "2. **The same with a robust membership bridge** at the call site.\n"
           "3. **The same with the affine smoothness step** via IsElliptic.\n\n"
           "TESTED 1: RS31a_fullBSD_Q.lean -> ok\nTESTED 2: RS31b_fullBSD_Q.lean -> ok\nTESTED 3: RS31c_fullBSD_Q.lean -> ok\n")
    r = check(bad, "thinkbigger")
    assert len(r["ideas"]) == 7 and r["missing"] == [4, 5, 6, 7], r   # the gate saw 7; 4 untested (the real refusal)
    good = bad.replace("The argument:\n   - Clear denominators with exist_integer_multiples_of_finite.\n"
                       "   - Take the primitive factor here now.\n   - The reduced point is nonzero and lies on a cubic.\n"
                       "   - smooth_of_good then gives smoothness.\n", "Clear denominators, primitive factor, smooth.\n")
    g = check(good, "thinkbigger")
    assert len(g["ideas"]) == 3 and g["missing"] == [] and g["dup_files"] == [], g
    d = check(good.replace("RS31c_fullBSD_Q.lean", "RS31b_fullBSD_Q.lean"), "thinkbigger")
    assert d["dup_files"] == ["RS31b_fullBSD_Q.lean"], d                 # a file may be used once per step
    # /solve 4 step 10 refusal, reproduced: ideas posted without the THINK BIGGER heading
    nh = check(good.replace("# THINK BIGGER", "## Step 10"), "thinkbigger")
    assert nh["no_heading"] == "THINK BIGGER", nh
    assert check(good, "thinkbigger")["no_heading"] is None
    # /solve 4 step 6 refusal, reproduced: a handoff sentence in the reply
    ho = check(good + "\nThe real core stayed handed off to the other session.\n", "thinkbigger")
    assert ho["handoff"], ho
    assert check(good, "thinkbigger")["handoff"] is None
    # /solve 4 step 5 refusal, reproduced: the quoted file:line:col was not in the last run's output
    log = "S4_07e_fullBSD_Q.lean:5712:4402: error: `simp` made no progress"
    assert kernel_quote_ok("KERNEL: `S4_07a_fullBSD_Q.lean:5712:4402: error`", log)[0] is False
    assert kernel_quote_ok("KERNEL: `S4_07e_fullBSD_Q.lean:5712:4402: error`", log)[0] is True
    print("selftest 6/6 PASS (+ KERNEL quote must be in the kernel log) | (step-18 sub-bullet inflation, flat list clean, duplicate TESTED file, missing door heading, handoff sentence)")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    if a[:1] == ["--selftest"]:
        selftest()
    else:
        door = a[a.index("--door") + 1] if "--door" in a else ""
        r = check(Path(a[0]).read_text(encoding="utf-8"), door)
        print(f"IDEAS {len(r['ideas'])} (as the gate counts them)")
        for i, s in enumerate(r["ideas"], 1):
            print(f"  {i}. {s[:90]}")
        print(f"TESTED {sorted(r['tested'])}  MISSING {r['missing']}  DUPLICATE FILES {r['dup_files']}")
        bad_k = False
        if "--log" in a:
            logs = "\n".join(Path(x).read_text(encoding="utf-8", errors="replace") for x in a[a.index("--log") + 1:] if not x.startswith("--"))
            ok, q = kernel_quote_ok(Path(a[0]).read_text(encoding="utf-8"), logs)
            if not ok:
                bad_k = True
                print(f"REFUSE: KERNEL quote {q} is not in the given kernel logs")
        if r["no_heading"]:
            print(f"REFUSE: no `{r['no_heading']}` heading line in the draft")
        if r["handoff"]:
            print(f"REFUSE: handoff wording: {r['handoff'][:160]}")
        sys.exit(1 if r["missing"] or r["dup_files"] or r["no_heading"] or r["handoff"] or bad_k else 0)
