"""Pre-fire lint for Lean tails: flags Mathlib names that drifted (renamed / never existed in the box's Mathlib),
each with its working replacement. Born /solve#3 step 21: five 40 s kernel refires this session were name drift.
Usage: python lean_name_drift.py FILE.lean [...]   |   python lean_name_drift.py --selftest
Exit 1 when any drifted name is found (fire only on exit 0)."""
import re
import sys

DRIFT = {
    "Int.emod_add_ediv": "Int.mul_ediv_add_emod (b * (a / b) + a % b = a)",
    "Int.ediv_add_emod": "Int.mul_ediv_add_emod",
    "Int.add_emod_self": "Int.add_mul_emod_self_left (write a + N*1)",
    "Real.exp_lt_one": "Real.exp_lt_exp.mpr then Real.exp_zero",
    "quadraticChar_mul": "map_mul (quadraticChar is a MulChar)",
    "ZMod.natCast_zmod_eq_zero_iff_dvd": "Ring.two_ne_zero / ZMod.natCast_self_eq_zero",
    "lt_or_le": "lt_or_ge",
    "Finset.card_insert_of_not_mem": "Finset.card_eq_three.mpr",
    "Finset.filter_card_add_filter_neg_card_eq_card": "Finset.card_filter_add_card_filter_not",
}
# lemma whose UNPRIMED form has a different statement than people expect
TRAPS = {
    r"quadraticChar_sq_one\b(?!')": "quadraticChar_sq_one is chi(a)^2 = 1; for chi(a^2) = 1 use quadraticChar_sq_one'",
}


def lint(text):
    hits = []
    for i, line in enumerate(text.splitlines(), 1):
        code = line.split("--")[0]
        for old, new in DRIFT.items():
            if re.search(r"(?<![\w.])" + re.escape(old) + r"(?![\w'])", code):
                hits.append((i, old, new))
        for pat, msg in TRAPS.items():
            if re.search(pat, code):
                hits.append((i, pat, msg))
    return hits


def selftest():
    bad = "  rw [Int.emod_add_ediv X n]\n  rw [quadraticChar_mul]\n  exact quadraticChar_sq_one hc0\n"
    good = "  rw [Int.mul_ediv_add_emod X n, map_mul, quadraticChar_sq_one' hc0]\n  -- Int.emod_add_ediv in a comment\n"
    n_bad, n_good = len(lint(bad)), len(lint(good))
    ok = n_bad == 3 and n_good == 0
    print("selftest: bad=%d (want 3) good=%d (want 0) -> %s" % (n_bad, n_good, "PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    total = 0
    for f in sys.argv[1:]:
        for i, old, new in lint(open(f, encoding="utf-8").read()):
            print("%s:%d  %s  ->  %s" % (f, i, old, new))
            total += 1
    print("DRIFT %d" % total)
    sys.exit(1 if total else 0)
