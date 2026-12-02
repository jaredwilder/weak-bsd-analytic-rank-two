import HeightBase
/-! An effective torsion criterion from one finite height box.
If a candidate non-torsion point is too small, its first N+1 multiples
would all fit in a box of at most N elements, a contradiction. -/
namespace FearlessHeight
open Height
set_option maxHeartbeats 10000000

theorem multiples_injective {A:Type*} [AddCommGroup A] (x:A)
    (hx:¬IsOfFinAddOrder x) : Function.Injective (fun n:ℕ=>n • x) := by
  intro a b he
  change a • x=b • x at he
  wlog hab:a≤b generalizing a b
  · exact (this he.symm (by omega)).symm
  by_contra hn
  apply hx
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨b-a,by omega,?_⟩
  rw [sub_nsmul x hab,he,add_neg_cancel]

theorem finite_box_torsion {A:Type*} [AddCommGroup A]
    (g:A→ℝ) (hg:∀ (x:A) (n:ℕ),g (n • x)=(n:ℝ)^2*g x)
    (B:ℝ) (hB:0<B) (N:ℕ) (S:Finset A)
    (hS:∀ x:A,g x≤B→x∈S) (hN:S.card≤N) (x:A)
    (hx:g x≤B/((N+1:ℕ):ℝ)^2) : IsOfFinAddOrder x := by
  classical
  by_contra hn
  let f : Fin (N+1)→A := fun i=>i.val • x
  have hi : Function.Injective f := fun a b he=>Fin.ext (multiples_injective x hn he)
  let T := Finset.univ.image f
  have hcard : T.card=N+1 := by
    unfold T
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hsub : T⊆S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    apply hS
    change g (i.val • x)≤B
    rw [hg x i.val]
    have hpos : (0:ℝ)<(N+1:ℕ) := by positivity
    have hle : (i.val:ℝ)≤(N+1:ℕ) := by exact_mod_cast i.isLt.le
    have hsq := pow_le_pow_left₀ (by positivity : 0≤(i.val:ℝ)) hle 2
    calc
      _ ≤ (i.val:ℝ)^2*(B/((N+1:ℕ):ℝ)^2) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ ((N+1:ℕ):ℝ)^2*(B/((N+1:ℕ):ℝ)^2) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = B := by field_simp
  have hh := Finset.card_le_card hsub
  omega

theorem canonical_zero_of_torsion {A:Type*} [AddCommGroup A]
    (g:A→ℝ) (hq:∀ x y,g (x+y)+g (x-y)=2*(g x+g y))
    (x:A) (hx:IsOfFinAddOrder x) : g x=0 := by
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have hh := canonical_nsmul hq x n
  rw [he,canonical_zero hq] at hh
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hn')

theorem near_naive_height_torsion {A:Type*} [AddCommGroup A]
    (g h:A→ℝ) (hq:∀ x y,g (x+y)+g (x-y)=2*(g x+g y))
    (D:ℝ) (hD:∀ x,|g x-h x|≤D)
    (B:ℝ) (hB:0<B) (S:Finset A) (hS:∀ x,h x≤B+D→x∈S)
    (x:A) (hx:g x≤B/((S.card+1:ℕ):ℝ)^2) : IsOfFinAddOrder x := by
  apply finite_box_torsion g (canonical_nsmul hq) B hB S.card S _ le_rfl x hx
  intro y hy
  apply hS
  have hh := (abs_le.mp (hD y)).1
  linarith

theorem height_gap {A:Type*} [AddCommGroup A]
    (g h:A→ℝ) (hq:∀ x y,g (x+y)+g (x-y)=2*(g x+g y))
    (D:ℝ) (hD:∀ x,|g x-h x|≤D)
    (hfin:∀ B:ℝ,{x | h x≤B}.Finite) :
    ∃ δ:ℝ,0<δ ∧ ∀ x:A, g x≤δ ↔ IsOfFinAddOrder x := by
  classical
  let S := (hfin (1+D)).toFinset
  let δ : ℝ := 1/((S.card+1:ℕ):ℝ)^2
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  intro x
  constructor
  · intro hx
    apply near_naive_height_torsion g h hq D hD 1 zero_lt_one S _ x hx
    intro y hy
    exact (hfin (1+D)).mem_toFinset.mpr hy
  · intro hx
    rw [canonical_zero_of_torsion g hq x hx]
    dsimp [δ]
    positivity

#print axioms multiples_injective
#print axioms finite_box_torsion
#print axioms canonical_zero_of_torsion
#print axioms near_naive_height_torsion
#print axioms height_gap
end FearlessHeight
