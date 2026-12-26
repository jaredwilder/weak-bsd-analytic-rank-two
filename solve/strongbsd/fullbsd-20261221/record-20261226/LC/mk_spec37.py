"""mk_spec37.py - LC37a/b/c specs (step 30): three routes at the one goal in its Sha form.

LC35e left one goal:  Sha = V,  V = Re L^(r)(1) * torsion^2 / (r! * (period * regulator) * Tamagawa).
  LC37a  two bounds: Sha <= V and V <= Sha (the two directions, joined by antisymmetry)
  LC37b  the ratio V / Sha = 1 (Sha nonzero is PROVED from the arithmetic number being positive)
  LC37c  V is a natural number n, and n = the order of Sha as natural numbers
usage: python -u LC/mk_spec37.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec33 as z  # noqa: E402
import mk_spec35 as v  # noqa: E402
import mk_spec36 as s  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
V = v.X + " * " + v.T + " ^ 2 / (" + v.D + " * " + v.TAM + ")"
SHAQ = "(Nat.card ↥(Affine.tateShafarevich E) : ℚ)"
TAIL = {
    "a": ("  refine le_antisymm ?LC_the_order_of_sha_is_at_most_the_L_side ?LC_the_L_side_is_at_most_the_order_of_sha\n"),
    "b": ("  have hShaQ : " + SHAQ + " ≠ 0 := by\n"
          "    intro hz\n    rw [hz, zero_mul, zero_div] at hqpos\n    exact lt_irrefl _ hqpos\n"
          "  have hSha : " + v.SHA + " ≠ 0 := by exact_mod_cast hShaQ\n"
          "  suffices h1 : " + V + " / " + v.SHA + " = 1 by\n"
          "    exact ((div_eq_one_iff_eq hSha).mp h1).symm\n"
          "  refine ?LC_the_L_side_divided_by_the_order_of_sha_is_one\n"),
    "c": ("  have hN : ∃ n : ℕ, " + V + " = (n : ℝ) ∧ n = Nat.card ↥(Affine.tateShafarevich E) := "
          "?LC_the_L_side_is_a_natural_number_and_that_number_is_the_order_of_sha\n"
          "  obtain ⟨n, hn, hn2⟩ := hN\n"
          "  rw [hn, hn2]\n"),
}
WORDS = {
    "a": "the one goal as two bounds: Sha <= L-side and L-side <= Sha",
    "b": "the one goal as a ratio: L-side / Sha = 1, with Sha nonzero PROVED",
    "c": "the one goal as: the L-side is a natural number n, and n is the order of Sha",
}


def main() -> int:
    body = v.BODY["e"]
    if body.count(s.OLD_TAIL) != 1:
        raise SystemExit("REFUSED: the LC35e body no longer ends with its one goal line")
    args = " htors hper hreg "
    call = "LC_leading_term_formula E L hLf" + args + "hR"
    for k in "abc":
        thm = (z.DOC + "theorem LC_leading_term_formula " + v.BINDERS + " :\n" + z.STMT + v.PRE +
               body.replace(s.OLD_TAIL, TAIL[k]) + "\n")
        edits = [{"from": z.PPART_FROM_ALL, "to": z.PPART_TO, "keep_to": True,
                  "new": "    have hLCq : (0 : ℚ) < q := hRq ▸ hR\n"
                         "    exact LC_leading_term_formula E L hLf" + args + "hLCq\n\n"},
                 {"old": z.j.S1_OLD, "new": z.s1(call)}, {"old": z.j.S2_OLD, "new": z.s2(call)},
                 {"old": z.ANCHOR_THM, "new": thm + z.ANCHOR_THM}]
        tag = "LC37%s (step 30; fire with: bash LC/lc_fire.sh --priv LC37%s_fullBSD_Q.lean): %s." % (k, k, WORDS[k])
        out = os.path.join(HERE, "spec_LC37%s.json" % k)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
