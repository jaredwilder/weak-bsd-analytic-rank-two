import Algebraicity
/-! All three actual conductor-level CM lattices, not only the small reduced representatives.
The norm-eight endomorphism is checked on their literal period bases. -/
namespace BSDCM
open Complex PeriodPair FearlessGeometry GPT6GZKFullStrike
noncomputable section
set_option maxHeartbeats 10000000
def actual (i:Fin 3) : PeriodPair where
  ω₁ := tau i
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    change (a:ℂ)*tau i+(b:ℂ)*1=0 at h
    have H := congrArg Complex.im h
    simp [Complex.mul_im] at H
    have ha : a=0 := H.resolve_right (ne_of_gt (tau_pos i))
    subst a
    simpa using h
def actual1 (i:Fin 3) := double (actual i)
def actual2 (i:Fin 3) := double (actual1 i)
def actual3 (i:Fin 3) := double (actual2 i)
def k (i:Fin 3) : ℤ := ![-13195431,-13195431,855415769] i
def l (i:Fin 3) : ℤ := ![1649429,1649429,-106926971] i
def a (i:Fin 3) : ℤ := ![27144100,190008700,190008700] i
def c (i:Fin 3) : ℤ := ![801829,114547,481383311] i
theorem t_action_one (i:Fin 3) : t=(k i:ℂ)+8*(a i:ℂ)*tau i := by
  rw [BSDReal.tau_expr]
  unfold t
  fin_cases i <;> norm_num [k,a,heegnerA,heegnerB] <;> ring
theorem t_action_tau (i:Fin 3) : t*tau i= -(c i:ℂ)+8*(l i:ℂ)*tau i := by
  have H := tau_quadratic i
  rw [t_action_one i]
  fin_cases i <;> norm_num [k,a,c,l,heegnerA,heegnerB,heegnerC] at H ⊢ <;> linear_combination H
theorem small_det (i:Fin 3) : k i*l i+a i*c i=1 := by fin_cases i <;> decide
theorem actual_lattice_eq (i:Fin 3) (x:ℂ) :
    x∈(actual3 i).lattice ↔ ∃ y∈(actual i).lattice,t*y=x := by
  have hd : (k i:ℂ)*(l i:ℂ)+(a i:ℂ)*(c i:ℂ)=1 := by exact_mod_cast small_det i
  constructor
  · intro hx
    obtain ⟨p,q,h⟩:=PeriodPair.mem_lattice.mp hx
    change (p:ℂ)*(2*(2*(2*tau i)))+(q:ℂ)*1=x at h
    let u : ℤ := p*k i-q*a i
    let v : ℤ := p*c i+q*l i
    refine ⟨(u:ℂ)*tau i+(v:ℂ)*1,PeriodPair.mem_lattice.mpr ⟨u,v,rfl⟩,?_⟩
    have ht:=t_action_tau i
    have h1:=t_action_one i
    dsimp [u,v]
    push_cast
    calc
      _ = (p*k i-q*a i)*(t*tau i)+(p*c i+q*l i)*t := by ring
      _ = x := by rw [ht,h1]
                  linear_combination (8*(p:ℂ)*tau i+(q:ℂ))*hd+h
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,q,rfl⟩:=PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨p*l i+q*a i,-p*c i+q*k i,?_⟩
    change ((p*l i+q*a i:ℤ):ℂ)*(2*(2*(2*tau i)))+((-p*c i+q*k i:ℤ):ℂ)*1=t*((p:ℂ)*tau i+(q:ℂ)*1)
    push_cast
    calc
      _ = (p:ℂ)*(-(c i:ℂ)+8*(l i:ℂ)*tau i)+(q:ℂ)*((k i:ℂ)+8*(a i:ℂ)*tau i) := by ring
      _ = _ := by rw [←t_action_tau,←t_action_one]; ring
def actualEquiv (i:Fin 3) : (actual i).lattice ≃ (actual3 i).lattice :=
  Equiv.ofBijective (fun y=>⟨t*(y:ℂ),(actual_lattice_eq i _).mpr ⟨y,y.property,rfl⟩⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact mul_left_cancel₀ t_ne (congrArg Subtype.val h)
    · intro x
      obtain ⟨y,hy,h⟩:=(actual_lattice_eq i _).mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext h⟩)
theorem actual_G_scale (i:Fin 3) (n:ℕ) : (actual3 i).G n=(t^n)⁻¹*(actual i).G n := by
  unfold PeriodPair.G
  rw [←(actualEquiv i).tsum_eq (fun l:(actual3 i).lattice=>((l:ℂ)^n)⁻¹),←tsum_mul_left]
  apply tsum_congr
  intro l
  change ((t*(l:ℂ))^n)⁻¹=(t^n)⁻¹*((l:ℂ)^n)⁻¹
  rw [mul_pow,mul_inv_rev,mul_comm]
theorem actual_j_cycle (i:Fin 3) : j (actual3 i)=j (actual i) := by
  have h2 : (actual3 i).g₂=(t^4)⁻¹*(actual i).g₂ := by unfold PeriodPair.g₂; rw [actual_G_scale]; ring
  have h3 : (actual3 i).g₃=(t^6)⁻¹*(actual i).g₃ := by unfold PeriodPair.g₃; rw [actual_G_scale]; ring
  unfold j
  rw [h2,h3]
  field_simp [t_ne,disc_ne (actual i),disc_ne (actual3 i)]
  <;> ring
theorem all_actual_CM_j_algebraic (i:Fin 3) : IsAlgebraic ℚ (j (actual i)) := by
  apply triangle_algebraic (j (actual i)) (j (actual1 i)) (j (actual2 i))
  · exact Phi_two (actual i)
  · exact Phi_two (actual1 i)
  · rw [←actual_j_cycle i]
    exact Phi_two (actual2 i)
#print axioms t_action_one
#print axioms t_action_tau
#print axioms small_det
#print axioms actual_lattice_eq
#print axioms actual_G_scale
#print axioms actual_j_cycle
#print axioms all_actual_CM_j_algebraic
end
end BSDCM
