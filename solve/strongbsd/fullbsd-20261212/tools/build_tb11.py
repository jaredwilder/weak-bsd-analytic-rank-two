"""build_tb11.py - step 11 (/kbk process round 1): full-proof files from TB10_6 (best base, 12 errors).

Each TB11_k is the ENTIRE fullBSD_Q proof with a different set of hole repairs; written LF.
  python build_tb11.py
"""
from __future__ import annotations

import pathlib

HERE = pathlib.Path(__file__).resolve().parent
SRC = (HERE / "TB10_6_fullBSD_Q.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
HEADER_TAIL = "  -- TB10_6 step 10 /thinkbigger"
THM = "theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by"

I34 = " " * 34
I36 = " " * 36
I38 = " " * 38

# hole 959: IntermediateField.adjoin_simple_smul_of_ne_zero does not exist -> show alpha in Q[c*alpha] directly
ADJ_OLD = (I34 + "rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hcint,\n"
           + I36 + "IntermediateField.adjoin_simple_smul_of_ne_zero hc0]\n"
           + I34 + "simpa using congrArg IntermediateField.toSubalgebra hα\n")
ADJ_A = (I34 + "rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hα,\n"
         + I36 + "IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic\n"
         + I38 + "(Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_le_iff, Set.singleton_subset_iff]\n"
         + I34 + "have hαc : α = ((c : ℚ)⁻¹) • (c • α) := by\n"
         + I36 + "rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc0), one_smul]\n"
         + I34 + "rw [hαc]\n"
         + I34 + "exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton_iff.mpr rfl)) _\n")
ADJ_B = (I34 + "apply top_le_iff.mp\n"
         + I34 + "rw [← IntermediateField.top_toSubalgebra, ← hα, IntermediateField.adjoin_toSubalgebra,\n"
         + I36 + "Algebra.adjoin_le_iff, Set.singleton_subset_iff]\n"
         + I34 + "have hαc : α = ((c : ℚ)⁻¹) • (c • α) := by\n"
         + I36 + "rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc0), one_smul]\n"
         + I34 + "rw [hαc]\n"
         + I34 + "exact Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _\n")

# hole 965 (TB11_2): `rw [hαc]` rewrote α inside ⟨c • α, hcint⟩ -> motive not type correct.
# ADJ_C: prove the scaled membership first, then fold it back with ← hαc (no α under a binder).
ADJ_TAIL_OLD = (I34 + "rw [hαc]\n"
                + I34 + "exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton_iff.mpr rfl)) _\n")
ADJ_C = ADJ_A.replace(ADJ_TAIL_OLD,
    I34 + "have key : ((c : ℚ)⁻¹) • (c • α) ∈ Algebra.adjoin ℚ\n"
    + I38 + "{algebraMap (NumberField.RingOfIntegers Lf) Lf ⟨c • α, hcint⟩} :=\n"
    + I36 + "Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton_iff.mpr rfl)) _\n"
    + I34 + "rw [← hαc] at key\n"
    + I34 + "exact key\n")
ADJ_D = ADJ_A.replace(ADJ_TAIL_OLD,
    I34 + "nth_rewrite 1 [hαc]\n"
    + I34 + "exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton_iff.mpr rfl)) _\n")
assert ADJ_C != ADJ_A and ADJ_D != ADJ_A

# hole 971:minpoly.separable_derivative_aeval_ne_zero does not exist -> Mathlib's own route
# (RingTheory/DedekindDomain/Different.lean:650, inside conductor_mul_differentIdeal)
SEP_OLD = (I36 + "exact (minpoly.separable_derivative_aeval_ne_zero ℤ xB))).trans\n")
SEP_NEW = (I36 + "intro h0\n"
           + I36 + "have hAx : IsIntegral ℤ xB := IsIntegralClosure.isIntegral ℤ Lf xB\n"
           + I36 + "have hne₁ : Polynomial.aeval (algebraMap _ Lf xB)\n"
           + I38 + "(Polynomial.derivative (minpoly ℚ (algebraMap _ Lf xB))) ≠ 0 :=\n"
           + I38 + "(Algebra.IsSeparable.isSeparable _ _).aeval_derivative_ne_zero (minpoly.aeval _ _)\n"
           + I36 + "rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ Lf hAx, Polynomial.derivative_map,\n"
           + I38 + "Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, h0, map_zero] at hne₁\n"
           + I36 + "exact hne₁ rfl)).trans\n")

# hole 908: simp only made no progress -> rewrite with the coboundary facts directly
SIMP_OLD = " " * 32 + "simp only [hm σℓ, hm τℓ]), inferInstance⟩\n"
SIMP_NEW = " " * 32 + "simp [hm]), inferInstance⟩\n"

HB = "set_option maxHeartbeats 1000000 in\n"

VARIANTS = {
    1: [(ADJ_OLD, ADJ_A), (SEP_OLD, SEP_NEW)],
    2: [(ADJ_OLD, ADJ_A), (SEP_OLD, SEP_NEW), (THM, HB + THM)],
    3: [(ADJ_OLD, ADJ_B), (SEP_OLD, SEP_NEW), (THM, HB + THM)],
    4: [(ADJ_OLD, ADJ_A), (SEP_OLD, SEP_NEW), (THM, HB + THM), (SIMP_OLD, SIMP_NEW)],
    # round-1 refire: HB is the default from here (TB11_1 without it re-hit the 43:0 / 1029-1054 timeouts)
    5: [(ADJ_OLD, ADJ_C), (SEP_OLD, SEP_NEW), (THM, HB + THM)],
    6: [(ADJ_OLD, ADJ_D), (SEP_OLD, SEP_NEW), (THM, HB + THM)],
}
ONLY = [int(a) for a in __import__("sys").argv[1:] if a.isdigit()]


def edit(t: str, old: str, new: str) -> str:
    if t.count(old) != 1:
        raise SystemExit(f"anchor count {t.count(old)} != 1: {old[:70]!r}")
    return t.replace(old, new)


def main() -> None:
    for k, edits in VARIANTS.items():
        if ONLY and k not in ONLY:
            continue
        if k >= 5 and not any(o == THM for o, _ in edits):
            raise SystemExit(f"TB11_{k}: heartbeats default missing")
        t = edit(SRC, HEADER_TAIL, f"  -- TB11_{k} step 11 /kbk process")
        for old, new in edits:
            t = edit(t, old, new)
        out = HERE / f"TB11_{k}_fullBSD_Q.lean"
        out.write_text(t, encoding="utf-8", newline="\n")
        print(out.name, len(t))


if __name__ == "__main__":
    main()
