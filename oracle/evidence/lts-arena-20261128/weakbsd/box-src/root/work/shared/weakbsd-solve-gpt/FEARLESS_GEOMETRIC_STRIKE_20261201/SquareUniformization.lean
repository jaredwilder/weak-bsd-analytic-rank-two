import E2605HeightGap
import E2605HeegnerArithmeticRelease
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
/-! Genuine square lattice uniformization of the congruent-number models.
The invariants and map are actual Mathlib Weierstrass P functions.
No modular descent or Gross-Zagier hypothesis is asserted. -/
namespace FearlessGeometry
open Complex PeriodPair Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def square : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    change a • (1:ℂ)+b • Complex.I=0 at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    exact ⟨hr,hi⟩

theorem mulI_mem (z:ℂ) (hz:z∈square.lattice) : I*z∈square.lattice := by
  obtain ⟨a,b,rfl⟩ := PeriodPair.mem_lattice.mp hz
  apply PeriodPair.mem_lattice.mpr
  refine ⟨-b,a,?_⟩
  simp [square,Complex.I_mul_I]
  calc
    _ = -(b:ℂ)+(a:ℂ)*I := by ring
    _ = I*((a:ℂ)+(b:ℂ)*I) := by
      linear_combination -(b:ℂ)*Complex.I_mul_I

noncomputable def rot : square.lattice ≃ square.lattice where
  toFun z := ⟨I*z,mulI_mem z z.property⟩
  invFun z := ⟨-(I*z),neg_mem (mulI_mem z z.property)⟩
  left_inv z := by
    apply Subtype.ext
    change -(I*(I*(z:ℂ)))=z
    rw [←mul_assoc,I_mul_I,neg_one_mul,neg_neg]
  right_inv z := by
    apply Subtype.ext
    change I*(-(I*(z:ℂ)))=z
    rw [mul_neg,←mul_assoc,I_mul_I,neg_one_mul,neg_neg]

theorem I6 : Complex.I^6=(-1:ℂ) := by rw [show (6:ℕ)=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]

theorem square_g3 : square.g₃=0 := by
  have hh : square.G 6= -square.G 6 := by
    unfold PeriodPair.G
    calc
      _ = ∑' l:square.lattice,(((rot l: square.lattice):ℂ)^6)⁻¹ := (rot.tsum_eq _).symm
      _ = _ := by
        rw [←tsum_neg]
        apply tsum_congr
        intro l
        change ((Complex.I*(l:ℂ))^6)⁻¹= -(((l:ℂ)^6)⁻¹)
        rw [mul_pow,I6,neg_one_mul,inv_neg]
  unfold PeriodPair.g₃
  have h0 := CharZero.eq_neg_self_iff.mp hh
  rw [h0,mul_zero]

theorem half_deriv_zero (L:PeriodPair) :
    L.derivWeierstrassP (L.ω₁/2)=0 := by
  have h := L.derivWeierstrassP_add_coe (-L.ω₁/2) ⟨L.ω₁,L.ω₁_mem_lattice⟩
  change L.derivWeierstrassP (-L.ω₁/2+L.ω₁)=_ at h
  rw [show -L.ω₁/2+L.ω₁=L.ω₁/2 by ring,neg_div,L.derivWeierstrassP_neg] at h
  exact CharZero.eq_neg_self_iff.mp h

theorem finite_order (L:PeriodPair) (z:ℂ) : meromorphicOrderAt L.weierstrassP z≠⊤ := by
  apply MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (U:=Set.univ) (x:=0) (fun w _=>L.meromorphic_weierstrassP w)
    isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [L.order_weierstrassP 0 (zero_mem _)]
  simp

theorem g2_nonzero_of_g3_zero (L:PeriodPair) (hg3:L.g₃=0) : L.g₂≠0 := by
  intro hg2
  let z := L.ω₁/2
  have hz : z∉L.lattice := L.ω₁_div_two_notMem_lattice
  have hD : L.derivWeierstrassP z=0 := half_deriv_zero L
  have he := L.derivWeierstrassP_sq z hz
  rw [hg2,hg3,hD] at he
  have hzero : L.weierstrassP z=0 := by
    simp at he
    exact he
  have ha := L.analyticOnNhd_weierstrassP z hz
  have hnon := finite_order L z
  have hpos : 0 < meromorphicOrderAt L.weierstrassP z := by
    rw [ha.meromorphicOrderAt_eq]
    have hn : analyticOrderAt L.weierstrassP z≠0 := ha.analyticOrderAt_ne_zero.mpr hzero
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (show analyticOrderAt L.weierstrassP z≠⊤ by
      intro h; apply hnon; simp [ha.meromorphicOrderAt_eq,h])
    rw [←hk] at hn ⊢
    simp at hn ⊢
    change (0:WithTop ℤ)<((k:ℤ):WithTop ℤ)
    have hp : 0<k := Nat.pos_of_ne_zero (fun h => hn (by rw [h]; rfl))
    exact_mod_cast hp
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hnon
  have hkpos : 0<k := by rw [←hk] at hpos; exact_mod_cast hpos
  have hd : meromorphicOrderAt L.derivWeierstrassP z=((k-1:ℤ):WithTop ℤ) := by
    rw [←L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hkpos.ne') hk.symm
  have heq : (fun w=>L.derivWeierstrassP w^2) =ᶠ[𝓝[≠] z]
      (fun w=>4*L.weierstrassP w^3) := by
    have hn : ∀ᶠ w in 𝓝 z,w∉L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with w hw
    simpa [hg2,hg3] using L.derivWeierstrassP_sq w hw
  have hh := meromorphicOrderAt_congr heq
  change meromorphicOrderAt (L.derivWeierstrassP ^ 2) z = meromorphicOrderAt ((fun _ : ℂ => (4:ℂ)) * L.weierstrassP ^ 3) z at hh
  rw [meromorphicOrderAt_pow (L.meromorphic_derivWeierstrassP z),
    meromorphicOrderAt_mul (analyticAt_const (v:=(4:ℂ))).meromorphicAt ((L.meromorphic_weierstrassP z).pow 3),
    meromorphicOrderAt_const,meromorphicOrderAt_pow (L.meromorphic_weierstrassP z),
    hd,←hk] at hh
  simp at hh
  have hcast : ((2*(k-1):ℤ):WithTop ℤ)=((3*k:ℤ):WithTop ℤ) := by
    push_cast
    exact hh
  have heqint : 2*(k-1)=3*k := WithTop.coe_injective hcast
  omega

theorem square_g2_ne : square.g₂≠0 := g2_nonzero_of_g3_zero square square_g3

#print axioms square_g3
#print axioms g2_nonzero_of_g3_zero
#print axioms square_g2_ne
end FearlessGeometry
