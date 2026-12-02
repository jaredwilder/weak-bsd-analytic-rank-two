import FearlessE41Descent
import FearlessRankCount
/-! Full arithmetic rank-two certificate for E_41, adapted from the Claude E29 descent.
The sixteen cosets are exhibited by literal rational points. -/
namespace FearlessE41Rank
open FearlessE41 FearlessE41.E41D WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def pt (x y : ℚ) (h : y^2=x^3-1681*x) : E41R.E.Point :=
  .some x y ((E41R.E.equation_iff_nonsingular).mp (by
    rw [Affine.equation_iff]; simp [E41R.E]; linear_combination h))

theorem pt_desc (x y : ℚ) (h : y^2=x^3-1681*x) :
    δh (pt x y h) = (if x=0 then E41D.sq (-1681) else E41D.sq x, if x=41 then E41D.sq 3362 else E41D.sq (x-41)) := by
  rfl

theorem pt_desc_scaled (x y d e u v : ℚ) (h : y^2=x^3-1681*x)
    (hx : x≠0) (hx' : x≠41) (hd : d≠0) (he : e≠0) (hu : u≠0) (hv : v≠0)
    (h1 : x=d*u^2) (h2 : x-41=e*v^2) :
    δh (pt x y h) = (E41D.sq d,E41D.sq e) := by
  rw [pt_desc,if_neg hx,if_neg hx']
  exact Prod.ext (by rw [h1,sq_scale _ _ hd hu]) (by rw [h2,sq_scale _ _ he hv])

noncomputable def points : Fin 16 → E41R.E.Point :=
  ![0,
    pt (0) (0) (by norm_num),
    pt (41) (0) (by norm_num),
    pt (-41) (0) (by norm_num),
    pt (-9) (120) (by norm_num),
    pt (841) (24360) (by norm_num),
    pt (1681/9) (67240/27) (by norm_num),
    pt (1025/16) (25215/64) (by norm_num),
    pt (-656/25) (20172/125) (by norm_num),
    pt (-64/25) (8184/125) (by norm_num),
    pt (42025/64) (8598315/512) (by norm_num),
    pt (18081/400) (1023729/8000) (by norm_num),
    pt (-16400/441) (974980/9261) (by norm_num),
    pt (-1681/841) (1412040/24389) (by norm_num),
    pt (44649/961) (4437840/29791) (by norm_num),
    pt (-39401/1089) (4168880/35937) (by norm_num)]

@[reducible] def codes : Fin 16 → ℚ × ℚ := ![(1,1), (-1,-41), (41,2), (-41,-82), (-1,-2), (1,2), (1,82), (41,41), (-41,-1), (-1,-1), (1,41), (41,1), (-41,-41), (-1,-82), (41,82), (-41,-2)]

theorem code_nonzero : ∀ i : Fin 16, (codes i).1 ≠ 0 ∧ (codes i).2 ≠ 0 := by decide
theorem code_separate : ∀ i j : Fin 16, i ≠ j →
    ¬ IsSquare ((codes i).1 * (codes j).1) ∨ ¬ IsSquare ((codes i).2 * (codes j).2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [codes] at h <;> norm_num [codes] <;>
    first | contradiction | (left; decide) | (right; decide)

theorem points_desc : ∀ i : Fin 16, δh (points i) = (E41D.sq (codes i).1,E41D.sq (codes i).2) := by
  intro i
  fin_cases i
  · change δh 0 = (E41D.sq 1,E41D.sq 1)
    rw [map_zero,sq_one']; rfl
  · change δh (pt 0 0 (by norm_num)) = (E41D.sq (-1),E41D.sq (-41))
    rw [pt_desc]; norm_num [sqm1681]
  · change δh (pt 41 0 (by norm_num)) = (E41D.sq 41,E41D.sq 2)
    rw [pt_desc]; norm_num [sq3362]
  · change δh (pt (-41) (0) (by norm_num)) = (E41D.sq (-41),E41D.sq (-82))
    exact pt_desc_scaled _ _ _ _ (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-9) (120) (by norm_num)) = (E41D.sq (-1),E41D.sq (-2))
    exact pt_desc_scaled _ _ _ _ (3) (5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (841) (24360) (by norm_num)) = (E41D.sq (1),E41D.sq (2))
    exact pt_desc_scaled _ _ _ _ (29) (20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (1681/9) (67240/27) (by norm_num)) = (E41D.sq (1),E41D.sq (82))
    exact pt_desc_scaled _ _ _ _ (41/3) (4/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (1025/16) (25215/64) (by norm_num)) = (E41D.sq (41),E41D.sq (41))
    exact pt_desc_scaled _ _ _ _ (5/4) (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-656/25) (20172/125) (by norm_num)) = (E41D.sq (-41),E41D.sq (-1))
    exact pt_desc_scaled _ _ _ _ (4/5) (41/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-64/25) (8184/125) (by norm_num)) = (E41D.sq (-1),E41D.sq (-1))
    exact pt_desc_scaled _ _ _ _ (8/5) (33/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (42025/64) (8598315/512) (by norm_num)) = (E41D.sq (1),E41D.sq (41))
    exact pt_desc_scaled _ _ _ _ (205/8) (31/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (18081/400) (1023729/8000) (by norm_num)) = (E41D.sq (41),E41D.sq (1))
    exact pt_desc_scaled _ _ _ _ (21/20) (41/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-16400/441) (974980/9261) (by norm_num)) = (E41D.sq (-41),E41D.sq (-41))
    exact pt_desc_scaled _ _ _ _ (20/21) (29/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-1681/841) (1412040/24389) (by norm_num)) = (E41D.sq (-1),E41D.sq (-82))
    exact pt_desc_scaled _ _ _ _ (41/29) (21/29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (44649/961) (4437840/29791) (by norm_num)) = (E41D.sq (41),E41D.sq (82))
    exact pt_desc_scaled _ _ _ _ (33/31) (8/31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-39401/1089) (4168880/35937) (by norm_num)) = (E41D.sq (-41),E41D.sq (-2))
    exact pt_desc_scaled _ _ _ _ (31/33) (205/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem sq_eq_imp_square (a b : ℚ) (ha : a≠0) (hb : b≠0) (h : E41D.sq a = E41D.sq b) :
    IsSquare (a*b) := by
  have hz : E41D.sq (a*b) = 0 := by rw [sq_mul _ _ ha hb,h,Q2_two]
  obtain ⟨r,hr,he⟩ := sq_zero_imp _ (mul_ne_zero ha hb) hz
  exact ⟨r,by simpa [pow_two] using he⟩

theorem desc_injective : Function.Injective (fun i : Fin 16 => δh (points i)) := by
  intro i j h
  by_contra hn
  change δh (points i) = δh (points j) at h
  rw [points_desc,points_desc] at h
  obtain ⟨hi1,hi2⟩ := code_nonzero i
  obtain ⟨hj1,hj2⟩ := code_nonzero j
  rcases code_separate i j hn with h1|h2
  · exact h1 (sq_eq_imp_square _ _ hi1 hj1 (congrArg Prod.fst h))
  · exact h2 (sq_eq_imp_square _ _ hi2 hj2 (congrArg Prod.snd h))

theorem quotient_card_lower :
    16 ≤ Nat.card (E41R.E.Point ⧸ (zsmulAddGroupHom (α := E41R.E.Point) 2).range) := by
  haveI : Finite δh.range := Finite.of_injective
    (fun x : δh.range => (⟨x.1,by obtain ⟨P,hP⟩ := x.property; rw [← hP]; exact δh_img P⟩ : S)) (fun a b h => Subtype.ext (congrArg (fun x : S => x.val) h))
  have h := Nat.card_le_card_of_injective
    (fun i : Fin 16 => (⟨δh (points i),⟨points i,rfl⟩⟩ : δh.range))
    (fun i j h => desc_injective (congrArg (fun x : δh.range => x.val) h))
  rw [← AddSubgroup.index_ker δh,δh_ker] at h
  simpa [AddSubgroup.index] using h

theorem quotient_card_exact :
    Nat.card (E41R.E.Point ⧸ (zsmulAddGroupHom (α := E41R.E.Point) 2).range) = 16 :=
  le_antisymm E41_descent_bound16_E quotient_card_lower

noncomputable def torsionSet : Finset E41R.E.Point :=
  [0,pt 0 0 (by norm_num),pt 41 0 (by norm_num),pt (-41) 0 (by norm_num)].toFinset

theorem torsion_mem (x : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker) : x.1 ∈ torsionSet := by
    rcases x with ⟨P,hP⟩
    rw [AddMonoidHom.mem_ker,zsmulAddGroupHom_apply,two_zsmul] at hP
    rcases P with _ | @⟨x,y,h⟩
    · change (0:E41R.E.Point) ∈ torsionSet
      simp [torsionSet]
    · have hy : y = 0 := by
        by_contra hn
        have hne : y ≠ E41R.E.negY x y := by
          simp [E41R.E,Affine.negY]; intro he; apply hn; linarith
        rw [Point.add_self_of_Y_ne hne] at hP
        cases hP
      subst y
      rcases y0_tors x h with rfl|rfl|rfl <;> simp [torsionSet,pt]
theorem torsion_injective : Function.Injective (fun x : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker =>
      (⟨x.1,torsion_mem x⟩ : torsionSet)) := fun a b h => Subtype.ext (congrArg (fun x : torsionSet => x.val) h)

theorem torsion_two_card_le :
    Nat.card (zsmulAddGroupHom (α := E41R.E.Point) 2).ker ≤ 4 := by
  have hc := Nat.card_le_card_of_injective _ torsion_injective
  rw [Nat.card_eq_finsetCard] at hc
  exact hc.trans (List.toFinset_card_le _ |>.trans (by simp [torsionSet]))

noncomputable def torsionPoints (i : Fin 4) : E41R.E.Point := points ⟨i.val,by omega⟩

theorem torsionPoints_kill (i : Fin 4) : (2:ℤ) • torsionPoints i = 0 := by
  fin_cases i
  · change (2:ℤ) • (0:E41R.E.Point) = 0
    exact zsmul_zero 2
  · change (2:ℤ) • pt 0 0 (by norm_num) = 0
    rw [two_zsmul]
    exact Point.add_self_of_Y_eq (by simp [E41R.E,Affine.negY])
  · change (2:ℤ) • pt 41 0 (by norm_num) = 0
    rw [two_zsmul]
    exact Point.add_self_of_Y_eq (by simp [E41R.E,Affine.negY])
  · change (2:ℤ) • pt (-41) 0 (by norm_num) = 0
    rw [two_zsmul]
    exact Point.add_self_of_Y_eq (by simp [E41R.E,Affine.negY])

theorem torsion_two_card_ge :
    4 ≤ Nat.card (zsmulAddGroupHom (α := E41R.E.Point) 2).ker := by
  haveI : Finite (zsmulAddGroupHom (α := E41R.E.Point) 2).ker := Finite.of_injective _ torsion_injective
  let f (i : Fin 4) : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker :=
    ⟨torsionPoints i,torsionPoints_kill i⟩
  have hi : Function.Injective f := by
    intro i j h
    have hh := congrArg (fun x : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker => x.val) h
    change points ⟨i.val,by omega⟩ = points ⟨j.val,by omega⟩ at hh
    have he := desc_injective (congrArg δh hh)
    exact Fin.ext (congrArg (fun x : Fin 16 => x.val) he)
  simpa using Nat.card_le_card_of_injective f hi

theorem rank_two : Module.finrank ℤ E41R.E.Point = 2 := by
  haveI : Module.Finite ℤ E41R.E.Point := mordell_weil_Q _
  have he := FearlessRankCount.two_index_exact E41R.E.Point
  rw [quotient_card_exact,le_antisymm torsion_two_card_le torsion_two_card_ge] at he
  have hp : (2:ℕ)^Module.finrank ℤ E41R.E.Point = 2^2 := by omega
  exact Nat.pow_right_injective (by norm_num : 1 < (2:ℕ)) hp

#print axioms points_desc
#print axioms desc_injective
#print axioms quotient_card_lower
#print axioms quotient_card_exact
#print axioms torsion_two_card_le
#print axioms rank_two
end FearlessE41Rank
