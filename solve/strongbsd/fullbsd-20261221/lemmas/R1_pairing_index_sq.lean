/-!
# Rank one: ⟨z, z⟩ = n² · Reg (Gemini ASK-3 node 4, cheapest node of `M8b1_rank_one_gross_zagier`)

Obligation Master, /kbk process set 3 round 5 (2026-12-21).  PASTE BLOCK for the spine: put it directly after
`regulator_ne_zero` (same section, same variable `E`).  It uses only Jared Wilder's Tower lemmas already in the
spine (`canonicalHeight_nsmul`, `canonicalHeight_neg`, `canonicalHeight_nonneg`, `neronTate_self`) and Mathlib
names checked at d13f23b7 (v3 after K8: paste EXACTLY ONE copy of the three ported lemmas - delete any other port; naiveHeight_nonneg via Height.logHeight_nonneg; zsmul_add for the Z-action on points) (`Module.Basis.sum_repr`, `Submodule.mem_torsion_iff`, `Submodule.Quotient.mk_out`,
`Matrix.det_unique`, `Int.eq_nat_or_neg`, `natCast_zsmul`, `neg_zsmul`, `Int.natAbs_sq`).
In Gross–Zagier this is the step that cancels Reg∞ identically: ĥ(y_K) / Reg = [E(ℚ)/tors : ℤ y_K]².
-/

/-- Ported verbatim from Jared Wilder's Tower (tower/Tower.lean): not in the spine's port closure. -/
theorem naiveHeight_nonneg (P : E.Point) : 0 ≤ P.naiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

theorem canonicalHeight_nonneg (P : E.Point) : 0 ≤ P.canonicalHeight := by
  obtain ⟨C, hC⟩ := canonical_spec E
  exact ge_of_tendsto (hC P).1 (Filter.Eventually.of_forall fun n => div_nonneg (naiveHeight_nonneg E _) (by positivity))

theorem canonicalHeight_neg (P : E.Point) : (-P).canonicalHeight = P.canonicalHeight := by
  have h := canonical_parallelogram E 0 P
  rw [zero_add, zero_sub, canonicalHeight_zero] at h
  linarith

/-- The canonical height is quadratic under integer multiples. -/
theorem canonicalHeight_zsmul (P : E.Point) (m : ℤ) :
    (m • P).canonicalHeight = (m : ℝ) ^ 2 * P.canonicalHeight := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [natCast_zsmul, canonicalHeight_nsmul]
    push_cast
    ring
  · rw [neg_zsmul, natCast_zsmul, canonicalHeight_neg, canonicalHeight_nsmul]
    push_cast
    ring

/-- Adding a torsion point does not change the canonical height. -/
theorem canonicalHeight_add_torsion (P t : E.Point) (ht : t ∈ Submodule.torsion ℤ E.Point) :
    (P + t).canonicalHeight = P.canonicalHeight := by
  obtain ⟨a, hat⟩ := (Submodule.mem_torsion_iff t).mp ht
  have hat' : (a : ℤ) • t = 0 := hat
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have h := canonicalHeight_zsmul E (P + t) (a : ℤ)
  rw [zsmul_add, hat', add_zero, canonicalHeight_zsmul] at h
  have hpos : ((a : ℤ) : ℝ) ^ 2 ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos h).symm

/-- Rank one: every non-torsion point has ⟨z, z⟩ = n² · Reg with n = [E(ℚ)/tors : ℤ z] > 0. -/
theorem pairing_eq_index_sq_mul_reg
    (h1 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 1)
    (z : E.Point) (hz : z ∉ Submodule.torsion ℤ E.Point) :
    ∃ n : ℕ, 0 < n ∧ z.neronTatePairing z = (n : ℝ) ^ 2 * Affine.Point.regulator E := by
  classical
  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
  have hsub : ∀ i j : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)), i = j :=
    fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)
  let i0 : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) := ⟨0, by omega⟩
  haveI : Unique (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) :=
    ⟨⟨i0⟩, fun i => hsub i _⟩
  set P0 : E.Point := Quotient.out (b i0) with hP0
  -- Reg = ĥ(P₀): the Gram matrix is 1 × 1
  have hReg : Affine.Point.regulator E = P0.canonicalHeight := by
    unfold Affine.Point.regulator
    rw [Matrix.det_unique, hsub default i0]
    change |P0.neronTatePairing P0| = _
    rw [neronTate_self, abs_of_nonneg (canonicalHeight_nonneg E _)]
  -- [z] = m • b i₀
  have hrep := b.sum_repr (Submodule.Quotient.mk z)
  rw [Finset.univ_unique, Finset.sum_singleton, hsub default i0] at hrep
  set m : ℤ := b.repr (Submodule.Quotient.mk z) i0 with hm
  have hmk : (Submodule.Quotient.mk P0 : E.Point ⧸ Submodule.torsion ℤ E.Point) = b i0 :=
    Submodule.Quotient.mk_out _
  have hmem : z - m • P0 ∈ Submodule.torsion ℤ E.Point := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hmk, hrep,
      sub_self]
  have hm0 : m ≠ 0 := by
    intro h0
    apply hz
    rw [← Submodule.Quotient.mk_eq_zero, ← hrep, h0, zero_smul]
  have hcan : z.canonicalHeight = (m : ℝ) ^ 2 * P0.canonicalHeight := by
    have hz' : z = m • P0 + (z - m • P0) := by abel
    rw [hz', canonicalHeight_add_torsion E _ _ hmem, canonicalHeight_zsmul]
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0, ?_⟩
  have hsq : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [neronTate_self, hcan, hReg, hsq]
