"""mk_spec34.py - LC34a/b/c specs (step 28): the one stated formula, with the proved facts put back under it.

LC33 stated the leading-term formula once but dropped two arguments the p-part theorem used to carry (they were
proved text in LC27a): at rank 0 the regulator is 1, and at positive rank the regulator is the Gram determinant of
the chosen independent points over the index squared. Here they are copied, verbatim, out of LC27a into the formula
theorem.
  LC34a  the whole formula as ONE goal, every rank at once, division cleared and sides exchanged
  LC34b  rank 0 with the regulator PROVED to be 1 (goal: real modular symbol = q * u * period integral);
         one positive-rank case
  LC34c  positive rank with the regulator PROVED to be Gram determinant / index^2; rank 0 on the modular symbol
usage: python -u LC/mk_spec34.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec33 as z  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = io.open(os.path.join(HERE, "..", "LC27a_fullBSD_Q.lean"), encoding="utf-8").read()
FR = z.FR


def lift(start_mark, end_mark):
    """Proved text of LC27a between two unique marks, moved two columns left (theorem body -> our bullet)."""
    if BASE.count(start_mark) != 1:
        raise SystemExit("REFUSED: start mark occurs %d times: %r" % (BASE.count(start_mark), start_mark[:60]))
    s = BASE.index(start_mark)
    e = BASE.find(end_mark, s)
    if e < 0:
        raise SystemExit("REFUSED: end mark not found after start: %r" % end_mark[:60])
    out = []
    for line in BASE[s:e].splitlines():
        if line.strip() and not line.startswith("  "):
            raise SystemExit("REFUSED: a lifted line is not indented: %r" % line[:60])
        out.append(line[2:])
    return "\n".join(out) + "\n"


RANK0_REG1 = (lift("    · have htop : Submodule.torsion",
                   "      obtain ⟨f, hf1, hfa, hLS⟩ := FullBSDQ.Formalizer.PeriodLink.period_link_of_curve") +
              "    obtain ⟨f, hf1, hfa, hLS⟩ := FullBSDQ.Formalizer.PeriodLink.period_link_of_curve (E : WeierstrassCurve ℚ)\n"
              "    rw [hLS L hLf]\n"
              "    obtain ⟨u, hu0, hu⟩ := S5_period_eq E\n"
              "    rw [hu]\n"
              "    refine ?LC_rank_zero_real_modular_symbol_is_arithmetic_number_times_rational_times_period_integral\n")
POS_GRAM = (lift("    · have hPind : ∀ v : Fin (Module.finrank",
                 "      rcases Nat.lt_or_ge 1 (Module.finrank ℤ (Affine.Point E)) with h2 | h1'") +
            "    refine ?LC_positive_rank_normalized_derivative_is_arithmetic_number_times_period_times_gram_determinant_over_index_squared\n")
ONE = ("  have hne : (↑(Nat.factorial (" + FR + ")) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)\n"
       "  rw [div_eq_iff hne]\n"
       "  rw [eq_comm]\n"
       "  have hfpos : (0 : ℝ) < ↑(Nat.factorial (" + FR + ")) := Nat.cast_pos.mpr (Nat.factorial_pos _)\n"
       "  refine ?LC_arithmetic_number_times_period_times_regulator_times_factorial_is_the_real_derivative_of_order_the_rank\n")
HEAD = z.DOC + "theorem LC_leading_term_formula " + z.BINDERS + " :\n" + z.STMT
THM = {
    "a": HEAD + ONE + "\n",
    "b": HEAD + z.SPLIT + RANK0_REG1 + z.POS["single"] + "\n",
    "c": HEAD + z.SPLIT + z.RANK0["symbol"] + POS_GRAM + "\n",
}
WORDS = {
    "a": "the leading-term formula as ONE goal for every rank at once (division cleared, sides exchanged)",
    "b": "rank 0 with the regulator PROVED to be 1 under the formula; one positive-rank case",
    "c": "positive rank with the regulator PROVED to be Gram determinant over index squared under the formula",
}


def main() -> int:
    call = "LC_leading_term_formula E L hLf"
    for s in "abc":
        edits = [{"from": z.PPART_FROM_ALL, "to": z.PPART_TO, "keep_to": True,
                  "new": "    exact LC_leading_term_formula E L hLf\n\n"},
                 {"old": z.j.S1_OLD, "new": z.s1(call)}, {"old": z.j.S2_OLD, "new": z.s2(call)},
                 {"old": z.ANCHOR_THM, "new": THM[s] + z.ANCHOR_THM}]
        tag = "LC34%s (step 28; fire with: bash LC/lc_fire.sh --priv LC34%s_fullBSD_Q.lean): %s." % (s, s, WORDS[s])
        out = os.path.join(HERE, "spec_LC34%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
