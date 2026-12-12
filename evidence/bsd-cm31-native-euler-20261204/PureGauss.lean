import Mathlib
/-! Exact pure Gauss sums for characters trivial on the base of a quadratic
finite field. Split into the coordinate lines; no analytic estimates. -/
namespace BSDPure
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)
abbrev K := QuadraticAlgebra F a b
variable [Fact (∀ r:F,r^2 ≠ a+b*r)] [Fintype (K a b)]

def imHom : K a b →+ F where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_coords (f:K a b→ℂ) : ∑ x, f x = ∑ y:F, ∑ x:F, f ⟨x,y⟩ := by
  calc
    _ = ∑ z:F×F, f ⟨z.2,z.1⟩ := Fintype.sum_equiv
      ((QuadraticAlgebra.equivProd a b).trans (Equiv.prodComm _ _)) _ _ (fun x=>by cases x; rfl)
    _ = _ := Fintype.sum_prod_type _

variable (χ : MulChar (K a b) ℂ)
  (hbase:∀ x:F,x≠0 → χ (⟨x,0⟩:K a b)=1)

include hbase

theorem slice_zero : ∑ x:F, χ (⟨x,0⟩:K a b) = (Fintype.card F:ℂ)-1 := by
  classical
  rw [Fintype.sum_eq_add_sum_compl 0]
  have hz : χ (⟨0,0⟩:K a b)=0 := by change χ 0=0; exact MulChar.map_zero χ
  rw [hz,zero_add]
  calc
    _ = ∑ x ∈ ({0}:Finset F)ᶜ, (1:ℂ) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hbase x (by simpa using hx)
    _ = _ := by rw [Finset.sum_const,Finset.card_compl]; simp [Nat.cast_sub (Fintype.one_lt_card (α:=F)).le]

theorem slice_nonzero (y:F) (hy:y≠0) :
    ∑ x:F, χ (⟨x,y⟩:K a b) = ∑ x:F, χ (⟨x,1⟩:K a b) := by
  calc
    _ = ∑ x:F, χ (⟨y*x,y⟩:K a b) :=
      Fintype.sum_bijective (fun x=>y*x) (Equiv.mulLeft₀ y hy).bijective _ _ (fun x=>rfl) |>.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      have he : (⟨y*x,y⟩:K a b) = ⟨y,0⟩ * ⟨x,1⟩ := by
        apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      rw [he,map_mul,hbase y hy,one_mul]

theorem slice_one (hne:χ≠1) : ∑ x:F, χ (⟨x,1⟩:K a b) = -1 := by
  classical
  have hh := MulChar.sum_eq_zero_of_ne_one hne
  rw [sum_coords a b, Fintype.sum_eq_add_sum_compl 0, slice_zero a b χ hbase] at hh
  have he : ∑ y ∈ ({0}:Finset F)ᶜ, ∑ x:F, χ (⟨x,y⟩:K a b) =
      ((Fintype.card F:ℂ)-1) * (∑ x:F, χ (⟨x,1⟩:K a b)) := by
    calc
      _ = ∑ y ∈ ({0}:Finset F)ᶜ, ∑ x:F, χ (⟨x,1⟩:K a b) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact slice_nonzero a b χ hbase y (by simpa using hy)
      _ = _ := by rw [Finset.sum_const,Finset.card_compl]; simp [nsmul_eq_mul,Nat.cast_sub (Fintype.one_lt_card (α:=F)).le]
  rw [he] at hh
  have hc : (Fintype.card F:ℂ)-1≠0 := by
    have h : 1 < Fintype.card F := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have hz : ((Fintype.card F:ℂ)-1)*((∑ x:F, χ (⟨x,1⟩:K a b))+1)=0 := by
    linear_combination hh
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hc)

theorem pure_gauss (hne:χ≠1) (ψ:AddChar F ℂ) (hψ:ψ≠1) :
    gaussSum χ (ψ.compAddMonoidHom (imHom a b)) = Fintype.card F := by
  classical
  unfold gaussSum
  rw [sum_coords a b, Fintype.sum_eq_add_sum_compl 0]
  have hslice (y:F) : ∑ x:F, χ (⟨x,y⟩:K a b) *
      (ψ.compAddMonoidHom (imHom a b)) ⟨x,y⟩ =
        (∑ x:F,χ (⟨x,y⟩:K a b))*ψ y := by
    rw [Finset.sum_mul]
    rfl
  simp_rw [hslice]
  rw [slice_zero a b χ hbase, AddChar.map_zero_eq_one, mul_one]
  have hsum : ∑ y ∈ ({0}:Finset F)ᶜ, ψ y = -1 := by
    have hh := AddChar.sum_eq_zero_of_ne_one hψ
    rw [Fintype.sum_eq_add_sum_compl 0,AddChar.map_zero_eq_one] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have he : ∑ y ∈ ({0}:Finset F)ᶜ, (∑ x:F,χ (⟨x,y⟩:K a b))*ψ y =
      (-1:ℂ)*∑ y ∈ ({0}:Finset F)ᶜ, ψ y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [slice_nonzero a b χ hbase y (by simpa using hy),slice_one a b χ hbase hne]
  rw [he,hsum]
  ring

omit hbase in
theorem pure_jacobi (χ η:MulChar (K a b) ℂ)
    (hc:∀ x:F,x≠0→χ (⟨x,0⟩:K a b)=1)
    (he:∀ x:F,x≠0→η (⟨x,0⟩:K a b)=1)
    (hχ:χ≠1) (hη:η≠1) (hχη:χ*η≠1)
    (ψ:AddChar F ℂ) (hψ:ψ≠1) :
    jacobiSum χ η = Fintype.card F := by
  have hprod:∀ x:F,x≠0→(χ*η) (⟨x,0⟩:K a b)=1 := by
    intro x hx
    rw [MulChar.mul_apply,hc x hx,he x hx,mul_one]
  have h := jacobiSum_mul_nontrivial hχη (ψ.compAddMonoidHom (imHom a b))
  rw [pure_gauss a b _ hprod hχη ψ hψ,pure_gauss a b χ hc hχ ψ hψ,
      pure_gauss a b η he hη ψ hψ] at h
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card F:ℂ)≠0) h

#print axioms pure_gauss
#print axioms pure_jacobi
end
end BSDPure
