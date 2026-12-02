import HeightGap
/-! Explicit all-rational-curve naive height box counting envelope. -/
namespace FearlessHeight
open Height
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def rats (M:ℕ) : Finset ℚ :=
  ((Finset.Icc (-(M:ℤ)) (M:ℤ)) ×ˢ Finset.range (M+1)).image
    (fun ij:ℤ×ℕ=>(ij.1:ℚ)/(ij.2:ℚ))

theorem rats_card (M:ℕ) : (rats M).card≤(2*M+1)*(M+1) := by
  unfold rats
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range,Int.card_Icc]
  have h : ((M:ℤ)+1-(-(M:ℤ))).toNat=2*M+1 := by omega
  rw [h]

theorem rat_mem (x:ℚ) (M:ℕ) (h: max x.num.natAbs x.den≤M) : x∈rats M := by
  unfold rats
  apply Finset.mem_image.mpr
  refine ⟨(x.num,x.den),?_,Rat.num_div_den x⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_range.mpr (by omega)⟩
  · have hh : ((x.num.natAbs:ℕ):ℤ)≤(M:ℤ) := by exact_mod_cast (le_max_left _ _ |>.trans h)
    omega
  · have hh : ((x.num.natAbs:ℕ):ℤ)≤(M:ℤ) := by exact_mod_cast (le_max_left _ _ |>.trans h)
    omega

theorem rat_height_mem (x:ℚ) (B:ℝ) (M:ℕ) (hM:Real.exp B≤M)
    (hx:logHeight₁ x≤B) : x∈rats M := by
  apply rat_mem
  rw [Rat.logHeight₁_eq_log_max] at hx
  have hh := Real.le_exp_of_log_le hx
  exact_mod_cast hh.trans hM

theorem fibre_cover (E:WeierstrassCurve.Affine ℚ) (x:ℚ) :
    ∃ S:Finset E.Point,S.card≤3 ∧ ∀ P:E.Point,P.xRep 0=x→P∈S := by
  classical
  by_cases h : ∃ Q:E.Point,Q.xRep=![x,1]
  · obtain ⟨Q,hQ⟩ := h
    refine ⟨{Q,-Q,0},Finset.card_le_three,?_⟩
    intro P hP
    match P with
    | 0 => simp
    | .some a b ha =>
      have he : (WeierstrassCurve.Affine.Point.some a b ha:E.Point).xRep=Q.xRep := by
        rw [hQ]
        simp_all [WeierstrassCurve.Affine.Point.xRep_some]
      rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp he with he|he
      · simp [he]
      · simp [he]
  · refine ⟨{0},by simp,?_⟩
    intro P hP
    match P with
    | 0 => simp
    | .some a b ha =>
      exfalso
      apply h
      refine ⟨.some a b ha,?_⟩
      simp_all [WeierstrassCurve.Affine.Point.xRep_some]

theorem explicit_naive_height_cover (E:WeierstrassCurve.Affine ℚ) (B:ℝ)
    (M:ℕ) (hM:Real.exp B≤M) :
    ∃ S:Finset E.Point,S.card≤3*((2*M+1)*(M+1)) ∧
      ∀ P:E.Point,P.mwHeight≤B→P∈S := by
  classical
  choose T hcard hcover using fibre_cover E
  let S := (rats M).biUnion T
  refine ⟨S,?_,?_⟩
  · unfold S
    calc
      _ ≤ ∑ x ∈ rats M,(T x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ rats M,3 := Finset.sum_le_sum (fun x _=>hcard x)
      _ = 3*(rats M).card := by simp; omega
      _ ≤ _ := Nat.mul_le_mul_left 3 (rats_card M)
  · intro P hP
    apply Finset.mem_biUnion.mpr
    refine ⟨P.xRep 0,?_,hcover _ P rfl⟩
    apply rat_height_mem _ B M hM
    simpa only [WeierstrassCurve.Affine.Point.mwHeight_eq_logHeight₁] using hP

#print axioms rats_card
#print axioms rat_height_mem
#print axioms fibre_cover
#print axioms explicit_naive_height_cover
end FearlessHeight
