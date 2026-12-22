/-
Obligation Master fill for T43a `FullBSDTower.gram_index_sq_any_rank` (12-21 evening).
NOT fired by the master (no Lean here). Every Mathlib name below is checked present in the pinned index
`graph/.mathlib_d13f23b.idx`, and each signature was read from the d13f23b7 source.

0. STATEMENT FIX (blocking). As written in T43a the lemma is FALSE: nothing ties `r` to the rank.
   With r = 0 on a rank-2 curve, det of the empty Gram matrix = 1, so it claims 1 = n^2 * Reg; on E34 Reg = 7.0997...
   (graph/wilder/P1/e34_p1.out), so no n exists. (A) inherits it: Gram(P) is r x r, Gram(basis) finrank x finrank.
   Add `(hr : Module.finrank ℤ E.Point = r)`. Call sites:
     r2:  FullBSDTower.gram_index_sq_any_rank E P hr2 hPind
     r3:  FullBSDTower.gram_index_sq_any_rank E P rfl hPind      (P : Fin (Module.finrank ℤ E.Point) → _)

1. (B) gram_det_nonneg: full proof below (PSD by integer -> rational -> real density).
2. (A) gram_change_of_basis: full skeleton below; ONE named sub-hole `?gram_congr` (Gram(P) = A Gram(Pb∘e) Aᵀ).
Paste both lemmas just above `gram_index_sq_any_rank` (after `canonicalHeight_add_torsion`, `canonical_lincomb`).
-/

/-- The Néron–Tate pairing kills torsion on the left. -/
theorem neronTate_torsion_left (t y : E.Point) (ht : t ∈ Submodule.torsion ℤ E.Point) :
    t.neronTatePairing y = 0 := by
  unfold Affine.Point.neronTatePairing
  have h1 := canonicalHeight_add_torsion E y t ht
  have h0 : t.canonicalHeight = 0 := by
    have := canonicalHeight_add_torsion E 0 t ht
    first
      | (simpa using this)
      | (rw [zero_add] at this; simpa using this)
  rw [add_comm t y, h1, h0]; ring

/-- (B) The Néron–Tate Gram matrix of any finite family is positive semidefinite. -/
theorem gram_posSemidef {ι : Type*} [Fintype ι] (P : ι → E.Point) :
    (Affine.Point.neronTateMatrix P).PosSemidef := by
  classical
  set M := Affine.Point.neronTateMatrix P with hM
  have hent : ∀ i j, M i j = (P i).neronTatePairing (P j) := fun i j => rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [hent, hent, neronTate_comm E (P j) (P i)]
    first | rfl | simp
  · intro x
    have hx : star x = x := by first | rfl | (funext i; simp) | simp
    rw [hx]
    -- integer vectors: vᵀ M v = ĥ(Σ vᵢ Pᵢ) ≥ 0
    have hZ : ∀ v : ι → ℤ, 0 ≤ (fun i => (v i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (v i : ℝ)) := fun v => by
      rw [hM, ← canonical_lincomb E P v]; exact canonicalHeight_nonneg E _
    -- rational vectors, by clearing denominators
    have hQ : ∀ q : ι → ℚ, 0 ≤ (fun i => (q i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (q i : ℝ)) := fun q => by
      set D : ℕ := ∏ i, (q i).den with hD
      have hDpos : (0 : ℝ) < D := by
        have : 0 < D := Finset.prod_pos fun i _ => Rat.den_pos (q i)
        exact_mod_cast this
      have hint : ∀ i, ∃ z : ℤ, (z : ℝ) = (D : ℝ) * (q i : ℝ) := fun i => by
        obtain ⟨k, hk⟩ : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        refine ⟨(q i).num * k, ?_⟩
        have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz (q i)
        rw [Rat.cast_def, hk]
        push_cast
        field_simp
        ring
      choose v hv using hint
      have hscale : (fun i => (v i : ℝ)) = (D : ℝ) • (fun i => (q i : ℝ)) :=
        funext fun i => by simp [hv]
      have h := hZ v
      rw [hscale, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
      by_contra hneg
      push_neg at hneg
      nlinarith [mul_neg_of_pos_of_neg (mul_pos hDpos hDpos) hneg]
    -- all real vectors: ℚ^ι is dense in ℝ^ι and q is continuous
    have hdense : DenseRange (Pi.map fun (_ : ι) (a : ℚ) => (a : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have hcont : Continuous fun y : ι → ℝ => y ⬝ᵥ (M *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hdense.induction_on (p := fun y => 0 ≤ y ⬝ᵥ (M *ᵥ y)) x
      (isClosed_le continuous_const hcont) fun q => hQ q

theorem gram_det_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → E.Point) :
    0 ≤ (Affine.Point.neronTateMatrix P).det :=
  (gram_posSemidef E P).det_nonneg

/-
At the T43a hole:   refine ?gram_det_nonneg   ~>   exact gram_det_nonneg' E _
-/

/-- (A) Change of basis: r = rank points independent modulo torsion have Gram determinant
d^2 * det Gram(basis of E(ℚ)/tors), with d = det of their coordinate matrix, d ≠ 0. -/
theorem gram_change_of_basis {r : ℕ} (P : Fin r → E.Point) (hr : Module.finrank ℤ E.Point = r)
    (hPind : ∀ v : Fin r → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ (Affine.Point.neronTateMatrix P).det =
      (d : ℝ) ^ 2 * (Affine.Point.neronTateMatrix
        (Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))).det := by
  classical
  set Q := E.Point ⧸ Submodule.torsion ℤ E.Point
  set b := Module.finBasis ℤ Q with hb
  -- rank of the quotient = rank of E(ℚ) (torsion has rank 0), exactly as hq1 in the r1 branch
  have hq : Module.finrank ℤ Q = r := by
    have h := Submodule.finrank_quotient_add_finrank (Submodule.torsion ℤ E.Point)
    rw [hr] at h
    have h0 : Module.finrank ℤ (Submodule.torsion ℤ E.Point) = 0 := by
      rw [Module.finrank_eq_zero_iff]
      intro x
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
      exact ⟨a, nonZeroDivisors.coe_ne_zero a, Subtype.ext ha⟩
    omega
  let e : Fin r ≃ Fin (Module.finrank ℤ Q) := finCongr hq.symm
  let Pb : Fin r → E.Point := fun j => Quotient.out (b (e j))
  -- coordinates of [P i] in the basis b, reindexed to Fin r
  let A : Matrix (Fin r) (Fin r) ℤ := fun i j => b.repr (Submodule.Quotient.mk (P i)) (e j)
  -- P i = Σ_j A i j • Pb j + (torsion)
  have hdecomp : ∀ i, P i - ∑ j, A i j • Pb j ∈ Submodule.torsion ℤ E.Point := fun i => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, map_sum]
    simp only [Submodule.Quotient.mk_smul, Pb, Submodule.Quotient.mk_out]
    rw [sub_eq_zero]
    conv_lhs => rw [← b.sum_repr (Submodule.Quotient.mk (P i))]
    exact (Fintype.sum_equiv e _ _ fun j => rfl).symm
  -- Gram(P) = A · Gram(Pb) · Aᵀ over ℝ (pairing is ℤ-bilinear and kills torsion)
  have hcongr : Affine.Point.neronTateMatrix P =
      (A.map (Int.cast : ℤ → ℝ)) * Affine.Point.neronTateMatrix Pb * (A.map (Int.cast : ℤ → ℝ))ᵀ := by
    refine ?gram_congr
  -- det A ≠ 0: a kernel vector would give a torsion integer combination of the P i
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv
    apply hPind v
    -- Σ vᵢ Pᵢ ≡ Σ_j (vᵀA)_j Pb_j = 0 modulo torsion
    have hmem : ∑ i, v i • P i ∈ Submodule.torsion ℤ E.Point := by
      have hsum : ∑ i, v i • P i =
          ∑ i, v i • (P i - ∑ j, A i j • Pb j) + ∑ j, (v ᵥ* A) j • Pb j := by
        simp only [smul_sub, Finset.sum_sub_distrib, Matrix.vecMul, dotProduct, Finset.smul_sum,
          smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm (f := fun j i => (v i * A i j) • Pb j)]
        abel
      rw [hsum, hvA]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hdecomp i)
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hmem
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨(a : ℤ), nonZeroDivisors.coe_ne_zero a, ha⟩
  refine ⟨A.det, hA, ?_⟩
  rw [hcongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det A]
  -- det Gram(Pb) = det Gram(basis) by reindexing along e
  have hre : (Affine.Point.neronTateMatrix Pb).det =
      (Affine.Point.neronTateMatrix (Quotient.out ∘ b)).det := by
    have : Affine.Point.neronTateMatrix Pb =
        (Affine.Point.neronTateMatrix (Quotient.out ∘ b)).submatrix e e := rfl
    rw [this, Matrix.det_submatrix_equiv_self]
  rw [hre]
  ring

/-
At the T43a hole:  replace the `obtain ⟨d, hd, hG⟩ ... := by refine ?gram_change_of_basis`
                   with      obtain ⟨d, hd, hG⟩ := gram_change_of_basis E P hr hPind
Names: all present at the pin (sum_comm / sum_equiv / isOfFinAddOrder_iff_zsmul_eq_zero are the @[to_additive]
twins of Finset.prod_comm / Fintype.prod_equiv / isOfFinOrder_iff_zpow_eq_one, read in the d13f23b7 source).
The one honest sub-hole left is ?gram_congr: entrywise, ⟨P i, P k⟩ = Σ_j Σ_l A i j A k l ⟨Pb j, Pb l⟩,
from hdecomp + neronTate_torsion_left + neronTate_sum_left + neronTate_comm.
-/
