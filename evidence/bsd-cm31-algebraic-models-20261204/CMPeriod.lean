import Invariants
/-! The norm-eight self-isogeny of the actual discriminant -31 period lattice. -/
namespace BSDCM
open Complex PeriodPair
noncomputable section
set_option maxHeartbeats 8000000
def t : ℂ := (1+BSDReal.D)/2
theorem t_sq : t^2-t+8=0 := by
  unfold t
  linear_combination BSDReal.D_sq/4
theorem t_pos : 0<t.im := by
  unfold t BSDReal.D
  rw [Complex.div_ofNat_im]
  simp [Complex.mul_im]
theorem t_ne : t≠0 := by intro h; have := t_pos; rw [h] at this; simp at this
def base : PeriodPair where
  ω₁ := 1
  ω₂ := t
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    change (a:ℂ)*1+(b:ℂ)*t=0 at h
    have H := congrArg Complex.im h
    simp [Complex.mul_im] at H
    have hb : b=0 := H.resolve_right (ne_of_gt t_pos)
    subst b
    simpa using h
def L1 := double base
def L2 := double L1
def L3 := double L2
theorem lattice3_eq (x:ℂ) : x∈L3.lattice ↔ ∃ y∈base.lattice, t*y=x := by
  constructor
  · intro hx
    obtain ⟨a,b,h⟩:=PeriodPair.mem_lattice.mp hx
    change (a:ℂ)*(2*(2*(2*1)))+(b:ℂ)*t=x at h
    refine ⟨((a+b:ℤ):ℂ)+(-a:ℤ)*t,PeriodPair.mem_lattice.mpr ⟨a+b,-a,by change _ = _; simp [base]⟩,?_⟩
    push_cast
    linear_combination -(a:ℂ)*t_sq+h
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,b,rfl⟩:=PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨-b,a+b,?_⟩
    change ((-b:ℤ):ℂ)*(2*(2*(2*1)))+((a+b:ℤ):ℂ)*t=t*((a:ℂ)*1+(b:ℂ)*t)
    push_cast
    linear_combination -(b:ℂ)*t_sq
def scaleEquiv : base.lattice ≃ L3.lattice :=
  Equiv.ofBijective (fun y=>⟨t*(y:ℂ),(lattice3_eq _).mpr ⟨y,y.property,rfl⟩⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact mul_left_cancel₀ t_ne (congrArg Subtype.val h)
    · intro x
      obtain ⟨y,hy,h⟩:=(lattice3_eq _).mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext h⟩)
theorem G_scale (n:ℕ) : L3.G n=(t^n)⁻¹*base.G n := by
  unfold PeriodPair.G
  rw [←scaleEquiv.tsum_eq (fun l:L3.lattice=>((l:ℂ)^n)⁻¹),←tsum_mul_left]
  apply tsum_congr
  intro l
  change ((t*(l:ℂ))^n)⁻¹=(t^n)⁻¹*((l:ℂ)^n)⁻¹
  rw [mul_pow,mul_inv_rev,mul_comm]
theorem g2_scale : L3.g₂=(t^4)⁻¹*base.g₂ := by
  unfold PeriodPair.g₂
  rw [G_scale]
  ring
theorem g3_scale : L3.g₃=(t^6)⁻¹*base.g₃ := by
  unfold PeriodPair.g₃
  rw [G_scale]
  ring
#print axioms t_sq
#print axioms lattice3_eq
#print axioms G_scale
#print axioms g2_scale
#print axioms g3_scale
end
end BSDCM
