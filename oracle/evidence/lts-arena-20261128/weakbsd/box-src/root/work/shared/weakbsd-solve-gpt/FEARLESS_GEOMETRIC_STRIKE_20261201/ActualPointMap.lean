import SquareUniformization
/-! Map the genuine complex torus coordinates to actual nonsingular points
of the base-changed congruent-number elliptic curve. -/
namespace FearlessGeometry
open Complex PeriodPair WeierstrassCurve WeierstrassCurve.Affine Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable abbrev EC (n:ℕ) : WeierstrassCurve ℂ :=
  (FearlessSquarefreeAnalytic.W n).baseChange ℂ

theorem EC_eq (n:ℕ) : EC n=⟨0,0,0,-((n:ℂ)^2),0⟩ := by
  ext <;> simp [EC,WeierstrassCurve.baseChange,FearlessSquarefreeCoeff.EnQ]

theorem EC_elliptic (n:ℕ) (hn:0<n) : (EC n).IsElliptic := by
  rw [EC_eq]
  constructor
  apply isUnit_iff_ne_zero.mpr
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,hnC]

theorem scale_exists (n:ℕ) (hn:0<n) : ∃ a:ℂ,a≠0 ∧ a^4*square.g₂=4*(n:ℂ)^2 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (4*(n:ℂ)^2/square.g₂) (n:=4) (by decide)
  have he := (eq_div_iff square_g2_ne).mp ha
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  refine ⟨a,?_,he⟩
  intro hz
  rw [hz] at he
  simp [hnC] at he

noncomputable def scale (n:ℕ) (hn:0<n) : ℂ := (scale_exists n hn).choose

theorem scale_ne (n:ℕ) (hn:0<n) : scale n hn≠0 := (scale_exists n hn).choose_spec.1

theorem scale_spec (n:ℕ) (hn:0<n) : scale n hn^4*square.g₂=4*(n:ℂ)^2 :=
  (scale_exists n hn).choose_spec.2

noncomputable def X (n:ℕ) (hn:0<n) (z:ℂ) : ℂ :=
  scale n hn^2*square.weierstrassP z
noncomputable def Y (n:ℕ) (hn:0<n) (z:ℂ) : ℂ :=
  scale n hn^3*square.derivWeierstrassP z/2

theorem XY_equation (n:ℕ) (hn:0<n) (z:ℂ) (hz:z∉square.lattice) :
    Y n hn z^2 = X n hn z^3-(n:ℂ)^2*X n hn z := by
  have h := square.derivWeierstrassP_sq z hz
  rw [square_g3,sub_zero] at h
  have hs := scale_spec n hn
  unfold X Y
  linear_combination (scale n hn^6/4)*h - (scale n hn^2*square.weierstrassP z/4)*hs

theorem XY_nonsingular (n:ℕ) (hn:0<n) (z:ℂ) (hz:z∉square.lattice) :
    (EC n).toAffine.Nonsingular (X n hn z) (Y n hn z) := by
  letI : (EC n).IsElliptic := EC_elliptic n hn
  apply equation_iff_nonsingular.mp
  apply ((EC n).toAffine.equation_iff _ _).mpr
  rw [EC_eq]
  simpa [sub_eq_add_neg] using XY_equation n hn z hz

noncomputable def point (n:ℕ) (hn:0<n) (z:ℂ) : (EC n).toAffine.Point := by
  classical
  exact if hz:z∈square.lattice then 0 else
    .some (X n hn z) (Y n hn z) (XY_nonsingular n hn z hz)

theorem point_periodic (n:ℕ) (hn:0<n) (z:ℂ) (l:square.lattice) :
    point n hn (z+l)=point n hn z := by
  have hl : z+(l:ℂ)∈square.lattice ↔ z∈square.lattice := by
    constructor
    · intro h
      simpa using sub_mem h l.property
    · intro h
      exact add_mem h l.property
  unfold point
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hl.mp h1))
  · exact False.elim (h1 (hl.mpr h2))
  · have hx : X n hn (z+l)=X n hn z := by unfold X; rw [square.weierstrassP_add_coe]
    have hy : Y n hn (z+l)=Y n hn z := by unfold Y; rw [square.derivWeierstrassP_add_coe]
    congr

theorem point_zero_iff (n:ℕ) (hn:0<n) (z:ℂ) :
    point n hn z=0 ↔ z∈square.lattice := by
  unfold point
  split_ifs <;> simp_all

theorem X_derivative (n:ℕ) (hn:0<n) (z:ℂ) (hz:z∉square.lattice) :
    HasDerivAt (X n hn) (2*Y n hn z/scale n hn) z := by
  have ha := square.analyticOnNhd_weierstrassP z hz
  have hd := ha.differentiableAt.hasDerivAt
  rw [square.deriv_weierstrassP] at hd
  have hh := hd.const_mul (scale n hn^2)
  have he : 2*Y n hn z/scale n hn=scale n hn^2*square.derivWeierstrassP z := by
    unfold Y
    field_simp [scale_ne n hn]
  rw [he]
  exact hh

#print axioms EC_elliptic
#print axioms scale_spec
#print axioms XY_equation
#print axioms point_periodic
#print axioms point_zero_iff
#print axioms X_derivative
end FearlessGeometry
