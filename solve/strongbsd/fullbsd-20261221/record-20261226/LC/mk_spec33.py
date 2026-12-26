"""mk_spec33.py - LC33a..h specs (step 27, /jspace): ONE STATED FORMULA serves both theorems.

On LC32a the kernel printed five errors, but two theorems were asking for the same thing: the first theorem
(proved_Q2a_shared_lead) wants the leading coefficient as a rational multiple of period * regulator in rank 1 and
rank 2+, and the p-part theorem (proved_Q2a_padic_part_bad_primes) wants it EQUAL to q * period * regulator in ranks
0, 1 and 2+ (q = |Sha| * Tamagawa / |torsion|^2). Here the formula is stated ONCE, as its own theorem just above the
first one, and all five places are PROVED from it. The kernel then counts the formula once.

Routes (the body of the formula theorem differs; rank 0 / positive rank / rank 2+ form):
  a  symbol   split 1 | 2+      divided        e  plain    one positive-rank case
  b  plain    split 1 | 2+      divided        f  plain    split 1 | 2+      no division
  d  symbol   split 1 | 2+      no division    g  symbol   split 1 | 2 | 3+  divided
  h  symbol   one positive-rank case
  c  the formula stated for POSITIVE rank only; rank 0 keeps its arithmetic form (LC32a) inside the p-part theorem
usage: python -u LC/mk_spec33.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec29 as j  # noqa: E402
import mk_spec32 as w  # noqa: E402

FR = "Module.finrank ℤ (Affine.Point E)"
STMT = ("    Complex.re (iteratedDeriv (" + FR + ") L (1 : ℂ)) /\n"
        "        (↑(Nat.factorial (" + FR + ")) : ℝ) =\n"
        "      ((" + j.QEXPR + " : ℚ) : ℝ) * period E * Affine.Point.regulator E := by\n")
BINDERS = ("(E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]\n"
           "    [pf : IsTopologicalGroup (Field.absoluteGaloisGroup ℚ)]\n"
           "    [pf1 : Module.Finite ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E))]\n"
           "    (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L)")
DOC = ("/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once. Both theorems below are proved from it. -/\n")

RANK0 = {
    "symbol": ("  · rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]\n"
               "    obtain ⟨f, hf1, hfa, hLS⟩ := FullBSDQ.Formalizer.PeriodLink.period_link_of_curve (E : WeierstrassCurve ℚ)\n"
               "    rw [hLS L hLf]\n"
               "    obtain ⟨u, hu0, hu⟩ := S5_period_eq E\n"
               "    rw [hu]\n"
               "    refine ?LC_rank_zero_real_modular_symbol_is_arithmetic_number_times_rational_times_period_integral_times_regulator\n"),
    "plain": ("  · rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]\n"
              "    refine ?LC_rank_zero_real_L_value_is_arithmetic_number_times_period_times_regulator\n"),
}
R1 = ("have hr1 : " + FR + " = 1 := by omega\n{I}rw [hr1, Nat.factorial_one, Nat.cast_one, div_one]\n"
      "{I}refine ?LC_rank_one_real_first_derivative_is_arithmetic_number_times_period_times_regulator\n")
R2_DIV = "refine ?LC_rank_two_up_normalized_derivative_is_arithmetic_number_times_period_times_regulator\n"
R2_NODIV = ("rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]\n"
            "{I}refine ?LC_rank_two_up_derivative_is_arithmetic_number_times_period_times_regulator_times_factorial\n")
POS = {
    "split_div": ("  · rcases Nat.lt_or_ge 1 (" + FR + ") with h2 | h1'\n    · " + R2_DIV +
                  "    · " + R1.replace("{I}", "      ")),
    "split_nodiv": ("  · rcases Nat.lt_or_ge 1 (" + FR + ") with h2 | h1'\n    · " + R2_NODIV.replace("{I}", "      ") +
                    "    · " + R1.replace("{I}", "      ")),
    "single": ("  · have hne : (↑(Nat.factorial (" + FR + ")) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)\n"
               "    rw [div_eq_iff hne]\n"
               "    refine ?LC_positive_rank_derivative_is_arithmetic_number_times_period_times_regulator_times_factorial\n"),
    "split3": ("  · rcases Nat.lt_or_ge 1 (" + FR + ") with h2 | h1'\n"
               "    · rcases Nat.lt_or_ge 2 (" + FR + ") with h3 | h2'\n"
               "      · refine ?LC_rank_three_up_normalized_derivative_is_arithmetic_number_times_period_times_regulator\n"
               "      · have hr2 : " + FR + " = 2 := by omega\n"
               "        rw [hr2]\n"
               "        refine ?LC_rank_two_normalized_second_derivative_is_arithmetic_number_times_period_times_regulator\n"
               "    · " + R1.replace("{I}", "      ")),
}
SPLIT = "  rcases Nat.eq_zero_or_pos (" + FR + ") with h0 | hpos\n"


def thm_all(rank0, pos):
    return (DOC + "theorem LC_leading_term_formula " + BINDERS + " :\n" + STMT + SPLIT + RANK0[rank0] + POS[pos] + "\n")


THM_POS = (DOC + "theorem LC_leading_term_formula_pos " + BINDERS + "\n"
           "    (hpos : 0 < " + FR + ") :\n" + STMT +
           "  rcases Nat.lt_or_ge 1 (" + FR + ") with h2 | h1'\n"
           "  · rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]\n"
           "    refine ?LC_rank_two_up_derivative_is_arithmetic_number_times_period_times_regulator_times_factorial\n"
           "  · " + R1.replace("{I}", "    ") + "\n")

ANCHOR_THM = "theorem proved_Q2a_shared_lead (E : Affine ℚ)"
PPART_FROM_ALL = "    rcases Nat.eq_zero_or_pos (Module.finrank ℤ (Affine.Point E)) with h0 | hpos\n    · have htop"
PPART_FROM_POS = "    · have hPind : ∀ v : Fin (Module.finrank"
PPART_TO = "/-- LC5 (615217b5, 12-24; probe LC/probe_psi.lean"


def s1(call):
    return (w.S1_HEAD + "          simp only [" + w.REIM + "]\n"
            "          have hLCf := " + call + "\n"
            "          rw [hr1, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hLCf\n"
            "          exact hLCf\n        exact hval")


def s2(call):
    return ("Affine.Point.regulator E\n      rw [hre]\n      exact ⟨" + j.QEXPR + ", " + call + "⟩")


ROUTES = {"a": ("symbol", "split_div"), "b": ("plain", "split_div"), "d": ("symbol", "split_nodiv"),
          "e": ("plain", "single"), "f": ("plain", "split_nodiv"), "g": ("symbol", "split3"), "h": ("symbol", "single")}
WORDS = {
    "a": "the formula stated once; rank 0 on the modular symbol, positive rank split 1 | 2+",
    "b": "the formula stated once; rank 0 on L(1) itself, positive rank split 1 | 2+",
    "c": "the formula stated for positive rank only; rank 0 keeps its arithmetic form inside the p-part theorem",
    "d": "the formula stated once; rank 0 on the modular symbol, rank 2+ with no division",
    "e": "the formula stated once; rank 0 on L(1), ONE positive-rank case with no division",
    "f": "the formula stated once; rank 0 on L(1), rank 2+ with no division",
    "g": "the formula stated once; rank 0 on the modular symbol, positive rank split 1 | 2 | 3+",
    "h": "the formula stated once; rank 0 on the modular symbol, ONE positive-rank case with no division",
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for s in "abcdefgh":
        if s == "c":
            call1 = "LC_leading_term_formula_pos E L hLf (by omega)"
            call2 = "LC_leading_term_formula_pos E L hLf (Nat.pos_of_ne_zero hr)"
            edits = [{"old": j.S3_OLD, "new": w.S3_PP},
                     {"from": PPART_FROM_POS, "to": PPART_TO, "keep_to": True,
                      "new": "    · exact LC_leading_term_formula_pos E L hLf hpos\n\n"},
                     {"old": j.S1_OLD, "new": s1(call1)}, {"old": j.S2_OLD, "new": s2(call2)},
                     {"old": ANCHOR_THM, "new": THM_POS + ANCHOR_THM}]
        else:
            call = "LC_leading_term_formula E L hLf"
            edits = [{"from": PPART_FROM_ALL, "to": PPART_TO, "keep_to": True,
                      "new": "    exact LC_leading_term_formula E L hLf\n\n"},
                     {"old": j.S1_OLD, "new": s1(call)}, {"old": j.S2_OLD, "new": s2(call)},
                     {"old": ANCHOR_THM, "new": thm_all(*ROUTES[s]) + ANCHOR_THM}]
        tag = "LC33%s (step 27; fire with: bash LC/lc_fire.sh --priv LC33%s_fullBSD_Q.lean): %s." % (s, s, WORDS[s])
        out = os.path.join(here, "spec_LC33%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
