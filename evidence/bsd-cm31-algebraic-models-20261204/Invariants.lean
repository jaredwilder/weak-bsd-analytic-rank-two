import IndexTwo
/-! Genuine g2 and g3 transformation under a two-isogeny of complex lattices. -/
namespace BSDCM
open Complex PeriodPair Filter Set GPT62Night
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000
theorem half_notMem (L:PeriodPair) : L.ω₁∉(double L).lattice := by
  have h : (double L).ω₁/2=L.ω₁ := by change 2*L.ω₁/2=L.ω₁; ring
  rw [←h]
  exact (double L).ω₁_div_two_notMem_lattice
theorem half_deriv (L:PeriodPair) : (double L).derivWeierstrassP L.ω₁=0 := by
  have h : (double L).ω₁/2=L.ω₁ := by change 2*L.ω₁/2=L.ω₁; ring
  rw [←h]
  exact FearlessGeometry.half_deriv_zero (double L)
theorem sum4 (L:PeriodPair) {x:ℂ} (hx:x∉L.lattice) :
    6*L.sumInvPow x 4=6*(L.weierstrassP x)^2-L.g₂/2 := by
  have H := L.deriv_derivWeierstrassPExcept_self x
  rw [L.derivWeierstrassPExcept_of_notMem x hx,(second_ode L hx).deriv] at H
  exact H.symm
theorem sum6 (L:PeriodPair) {x:ℂ} (hx:x∉L.lattice) (h0:L.derivWeierstrassP x=0) :
    120*L.sumInvPow x 6=72*(L.weierstrassP x)^3-6*L.g₂*L.weierstrassP x := by
  have H := L.iteratedDeriv_derivWeierstrassPExcept_self x (n:=3)
  rw [L.derivWeierstrassPExcept_of_notMem x hx] at H
  norm_num at H
  have hD : deriv L.derivWeierstrassP =ᶠ[nhds x] (fun t=>6*L.weierstrassP t^2-L.g₂/2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with t ht
    exact (second_ode L ht).deriv
  have hDD : deriv (deriv L.derivWeierstrassP) =ᶠ[nhds x] (fun t=>12*L.weierstrassP t*L.derivWeierstrassP t) := by
    filter_upwards [hD.deriv,L.isClosed_lattice.isOpen_compl.mem_nhds hx] with t h ht
    rw [h]
    have hh := (((first_ode L ht).pow 2).const_mul 6).sub_const (L.g₂/2)
    change HasDerivAt (fun t=>6*L.weierstrassP t^2-L.g₂/2) _ t at hh
    rw [hh.deriv]
    ring
  have h3 := hDD.deriv_eq
  have hh := (((first_ode L hx).const_mul 12).fun_mul (second_ode L hx))
  rw [hh.deriv,h0] at h3
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at H
  linear_combination H.symm+h3
theorem transform (L:PeriodPair) :
    let M:=double L
    let e:=M.weierstrassP L.ω₁
    M.g₃=4*e^3-M.g₂*e ∧ L.g₂=60*e^2-4*M.g₂ ∧ L.g₃=88*e^3-8*M.g₂*e := by
  dsimp only
  let M:=double L
  let e:=M.weierstrassP L.ω₁
  have hc := M.derivWeierstrassP_sq L.ω₁ (half_notMem L)
  rw [half_deriv L] at hc
  have h4:=sum4 M (half_notMem L)
  have h6:=sum6 M (half_notMem L) (half_deriv L)
  have H4:=G_split L 4 (by decide)
  have H6:=G_split L 6 (by decide)
  change 0^2=4*e^3-M.g₂*e-M.g₃ at hc
  refine ⟨by linear_combination hc,?_,?_⟩
  · unfold PeriodPair.g₂ at h4 ⊢
    change 60*L.G 4=60*e^2-4*(60*M.G 4)
    rw [H4]
    linear_combination 10*h4
  · unfold PeriodPair.g₃
    rw [H6]
    rw [mul_add]
    change 140*M.G 6+140*M.sumInvPow L.ω₁ 6=88*e^3-8*M.g₂*e
    change 0^2=4*e^3-M.g₂*e-140*M.G 6 at hc
    linear_combination (7/6:ℂ)*h6+hc
#print axioms sum4
#print axioms sum6
#print axioms transform
end
end BSDCM
