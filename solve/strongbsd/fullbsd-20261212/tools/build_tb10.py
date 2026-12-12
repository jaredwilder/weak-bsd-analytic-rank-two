"""Build TB10_k_fullBSD_Q.lean idea files from FROZEN3 (step 10 /thinkbigger).

Each file = FROZEN3 + one idea's edit + a tag on the theorem header line.
Exits non-zero if any anchor text is missing (no silent no-op edit).
"""
import sys
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "FROZEN3_fullBSD_Q.lean").read_text(encoding="utf-8")
HEADER = "theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by"

RAM_OLD = """                          have hQ1 : (Ideal.span {(ℓ : ℤ)}).ramificationIdx' Q = 1 := by
                            rw [Ideal.ramificationIdx'_eq_ramificationIdxIn (G := M ≃ₐ[ℚ] M), ← hI, htriv]
                          rw [htower] at hQ1
                          simpa [Ideal.ramificationIdx'] using Nat.eq_one_of_mul_eq_one_right hQ1"""
RAM_NEW = """                          haveI := hQmax.isPrime
                          have hQ1 : Q.ramificationIdx ℤ = 1 := by
                            rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ℓ : ℤ)}) Q
                              (M ≃ₐ[ℚ] M), ← hI, htriv]
                          rw [Ideal.ramificationIdx_tower (R := ℤ) (S := NumberField.RingOfIntegers Lf)
                            (q := P) (r := Q)] at hQ1
                          exact (Nat.mul_eq_one.mp hQ1).1"""
TOWER_OLD = "                          have htower := Ideal.ramificationIdx'_algebra_tower' (Ideal.span {(ℓ : ℤ)}) P Q\n"

SEP_OLD = "                                    exact (minpoly.separable_derivative_aeval_ne_zero ℤ xB))).trans"
SEP_NEW = """                                    have hne₁ := (Algebra.IsSeparable.isSeparable ℚ
                                      (algebraMap (NumberField.RingOfIntegers Lf) Lf xB)).aeval_derivative_ne_zero
                                      (minpoly.aeval _ _)
                                    rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ Lf (xB.isIntegral_coe),
                                      Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
                                      Polynomial.aeval_algebraMap_apply] at hne₁
                                    exact fun h0 => hne₁ (by rw [h0, map_zero]))).trans"""

ADJ_OLD = """                                  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hcint,
                                    IntermediateField.adjoin_simple_smul_of_ne_zero hc0]
                                  simpa using congrArg IntermediateField.toSubalgebra hα"""
ADJ_NEW = """                                  have hcα : ℚ⟮(c : ℚ) • α⟯ = ⊤ := by
                                    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
                                    have hmem : (c : ℚ) • α ∈ ℚ⟮(c : ℚ) • α⟯ :=
                                      IntermediateField.mem_adjoin_simple_self ℚ _
                                    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
                                    simpa [smul_smul, inv_mul_cancel₀ hc'] using
                                      IntermediateField.smul_mem _ (x := (c : ℚ)⁻¹) hmem
                                  have hfin : IsAlgebraic ℚ ((c : ℚ) • α) := .of_finite ℚ _
                                  have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hfin
                                  rw [hcα, IntermediateField.top_toSubalgebra] at this
                                  simpa [Algebra.adjoin_singleton_eq_range_aeval, Int.cast_smul_eq_zsmul]
                                    using this.symm"""

TOR_OLD = """      exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,
        by ext; simpa [natCast_zsmul] using hx⟩"""
TOR_NEW = """      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
      apply Subtype.ext
      change ((n : ℤ) • (x : E.Point)) = 0
      rw [natCast_zsmul]
      exact hx"""
TOR_HB_OLD = "    haveI : Finite (AddCommGroup.torsion E.Point) := by\n"
TOR_HB_NEW = "    set_option maxHeartbeats 800000 in\n    haveI : Finite (AddCommGroup.torsion E.Point) := by\n"


def edit(text, old, new):
    if old not in text:
        sys.exit(f"ANCHOR MISSING: {old[:80]!r}")
    return text.replace(old, new, 1)


IDEAS = {
    1: [(TOWER_OLD, ""), (RAM_OLD, RAM_NEW)],
    2: [(SEP_OLD, SEP_NEW)],
    3: [(ADJ_OLD, ADJ_NEW)],
    4: [(TOR_OLD, TOR_NEW), (TOR_HB_OLD, TOR_HB_NEW)],
    5: [(TOWER_OLD, ""), (RAM_OLD, RAM_NEW), (SEP_OLD, SEP_NEW), (ADJ_OLD, ADJ_NEW),
        (TOR_OLD, TOR_NEW), (TOR_HB_OLD, TOR_HB_NEW)],
}

for k, edits in IDEAS.items():
    t = SRC
    for old, new in edits:
        t = edit(t, old, new)
    t = edit(t, HEADER, HEADER + f"  -- TB10_{k} step 10 /thinkbigger")
    out = HERE / f"TB10_{k}_fullBSD_Q.lean"
    out.write_text(t, encoding="utf-8", newline="\n")  # 12-11 ops: LF like FROZEN3 (CRLF made every diff noise)
    print(out.name, len(t))
