import Nonconstant
namespace BSDReal
open Complex FearlessGeometry
noncomputable section
set_option maxHeartbeats 6000000
abbrev cj := starRingEnd ℂ
theorem lattice_conj (x:ℂ) (hx:x∈square.lattice) : cj x∈square.lattice := by
  obtain ⟨a,b,rfl⟩:=PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨a,-b,?_⟩
  simp [square, map_add,map_mul,Complex.conj_I]
theorem lattice_conj_iff (x:ℂ) : cj x∈square.lattice ↔ x∈square.lattice :=
  ⟨fun h=>by simpa using lattice_conj _ h,lattice_conj x⟩
def eConj : square.lattice ≃ square.lattice where
  toFun x := ⟨cj x,lattice_conj _ x.property⟩
  invFun x := ⟨cj x,lattice_conj _ x.property⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
theorem square_G_conj (n:ℕ) : cj (square.G n)=square.G n := by
  unfold PeriodPair.G
  change conjCLE (∑' l:square.lattice, ((l:ℂ)^n)⁻¹) = _
  rw [conjCLE.map_tsum]
  calc
    _ = ∑' l:square.lattice, (((eConj l: square.lattice):ℂ)^n)⁻¹ := by
      apply tsum_congr
      intro l
      change cj (((l:ℂ)^n)⁻¹) = _
      simp [eConj,map_inv₀,map_pow]
    _ = _ := eConj.tsum_eq (fun l : square.lattice => ((l:ℂ)^n)⁻¹)
theorem g2_conj : cj square.g₂ = square.g₂ := by
  unfold PeriodPair.g₂
  rw [map_mul,square_G_conj]
  rw [show (60:ℂ)=((60:ℕ):ℂ) by rfl,map_natCast]
theorem wp_conj (z:ℂ) : cj (square.weierstrassP z) = square.weierstrassP (cj z) := by
  unfold PeriodPair.weierstrassP
  change conjCLE (∑' l:square.lattice, (1/(z-l)^2-1/(l:ℂ)^2)) = _
  rw [conjCLE.map_tsum]
  calc
    _ = ∑' l:square.lattice, (1/(cj z-(eConj l:ℂ))^2-1/(eConj l:ℂ)^2) := by
      apply tsum_congr
      intro l
      change cj (1/(z-(l:ℂ))^2-1/(l:ℂ)^2)=_
      simp [eConj,cj,map_div₀,map_sub,map_pow]
    _ = _ := eConj.tsum_eq (fun l : square.lattice => 1/(cj z-(l:ℂ))^2-1/(l:ℂ)^2)
theorem wpd_conj (z:ℂ) : cj (square.derivWeierstrassP z) = square.derivWeierstrassP (cj z) := by
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg]
  congr 1
  change conjCLE (∑' l:square.lattice, 2/(z-l)^3) = _
  rw [conjCLE.map_tsum]
  calc
    _ = ∑' l:square.lattice, 2/(cj z-(eConj l:ℂ))^3 := by
      apply tsum_congr
      intro l
      change cj (2/(z-(l:ℂ))^3)=_
      rw [show (2:ℂ)=((2:ℕ):ℂ) by rfl]
      simp [eConj,map_sub,map_pow]
      have h2 : cj (2:ℂ)=2 := map_natCast cj 2
      rw [h2]
    _ = _ := eConj.tsum_eq (fun l : square.lattice => 2/(cj z-(l:ℂ))^3)
theorem qparam_conj (z:ℂ) : Function.Periodic.qParam 1 (-cj z)=cj (Function.Periodic.qParam 1 z) := by
  unfold Function.Periodic.qParam
  rw [←Complex.exp_conj]
  rw [show (2:ℂ)=((2:ℕ):ℂ) by rfl]
  simp [map_mul,conj_I,Complex.conj_ofReal]
  have h2 : cj (2:ℂ)=2 := map_natCast cj 2
  rw [h2]
theorem qlog_conj (W:WeierstrassCurve ℚ) (z:ℂ) : qlog W (-cj z)=cj (qlog W z) := by
  unfold qlog primitive
  rw [qparam_conj]
  change _ = conjCLE (∑' k:ℕ, FearlessJensen.A W k / ((k:ℂ)+1)*(Function.Periodic.qParam 1 z)^(k+1))
  rw [conjCLE.map_tsum]
  apply tsum_congr
  intro k
  change _ = cj (FearlessJensen.A W k / ((k:ℂ)+1)*(Function.Periodic.qParam 1 z)^(k+1))
  simp [FearlessJensen.A,map_mul,map_div₀,map_add,map_pow]
#print axioms lattice_conj
#print axioms g2_conj
#print axioms wp_conj
#print axioms wpd_conj
#print axioms qlog_conj
end
end BSDReal
