import FourierPrimitive
/-! An actual analytic candidate for a modular parametrization and its
three-point CM sum on E2605(C). Modularity, the correct global period
normalization, Galois descent and Gross-Zagier are NOT assumed. -/
namespace FearlessGeometry
open Complex WeierstrassCurve WeierstrassCurve.Affine FearlessSquarefreeAnalytic
open GPT6GZKFullStrike
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def arg (n:ℕ) (hn:0<n) (m:ℂ) (z:ℂ) : ℂ :=
  scale n hn*m*qlog (W n) z

noncomputable def phi (n:ℕ) (hn:0<n) (m:ℂ) (z:ℂ) :
    (EC n).toAffine.Point := point n hn (arg n hn m z)

theorem phi_period_one (n:ℕ) (hn:0<n) (m z:ℂ) :
    phi n hn m (z+1)=phi n hn m z := by
  simp [phi,arg,qlog_period_one]

theorem phi_pullback (n:ℕ) (hn:0<n) (m z:ℂ) (hz:0<z.im)
    (harg:arg n hn m z∉square.lattice) :
    HasDerivAt (fun w=>X n hn (arg n hn m w))
      (2*Y n hn (arg n hn m z) * (m*(2*Real.pi*I*
        FearlessUniversalFourier.disk (W n) (Function.Periodic.qParam 1 z)))) z := by
  have hh := (qlog_deriv (W n) z hz).const_mul (scale n hn*m)
  have hc := (X_derivative n hn (arg n hn m z) harg).comp z hh
  have he : (2*Y n hn (arg n hn m z)/scale n hn)*
      (scale n hn*m*(2*Real.pi*I*FearlessUniversalFourier.disk (W n) (Function.Periodic.qParam 1 z))) =
      2*Y n hn (arg n hn m z)*(m*(2*Real.pi*I*FearlessUniversalFourier.disk (W n) (Function.Periodic.qParam 1 z))) := by
    field_simp [scale_ne n hn]
    <;> ring
  change HasDerivAt (fun w=>X n hn (arg n hn m w)) _ z at hc
  rw [he] at hc
  exact hc

noncomputable def tau (i:Fin 3) : ℂ :=
  (-(heegnerB i:ℂ)+(Real.sqrt 31:ℂ)*I)/(2*(heegnerA i:ℂ))

theorem A_pos (i:Fin 3) : 0<heegnerA i :=
  (heegner_three_all_primitive_discriminant_minus31 i).1

theorem tau_im (i:Fin 3) : (tau i).im=Real.sqrt 31/(2*(heegnerA i:ℝ)) := by
  unfold tau
  have he : (2*(heegnerA i:ℂ))=((2*(heegnerA i:ℝ)):ℂ) := by push_cast; rfl
  rw [Complex.div_im]
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  have hA : (heegnerA i:ℝ)≠0 := by exact_mod_cast (A_pos i).ne'
  field_simp [hA]

theorem tau_pos (i:Fin 3) : 0<(tau i).im := by
  rw [tau_im]
  have h := A_pos i
  positivity

theorem tau_quadratic (i:Fin 3) :
    (heegnerA i:ℂ)*(tau i)^2+(heegnerB i:ℂ)*tau i+(heegnerC i:ℂ)=0 := by
  have hA : (heegnerA i:ℂ)≠0 := by exact_mod_cast (A_pos i).ne'
  have hd := (heegner_three_all_primitive_discriminant_minus31 i).2.2.2.1
  have hdC : (heegnerB i:ℂ)^2-4*(heegnerA i:ℂ)*(heegnerC i:ℂ)= -31 := by exact_mod_cast hd
  have hs : (Real.sqrt 31:ℂ)^2=31 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hsI : ((Real.sqrt 31:ℂ)*I)^2= -31 := by rw [mul_pow,hs,Complex.I_sq]; ring
  unfold tau
  field_simp [hA]
  linear_combination hsI-hdC

noncomputable def cmPoint (m:ℂ) (i:Fin 3) : (EC 2605).toAffine.Point :=
  phi 2605 (by decide) m (tau i)

noncomputable def cmSum (m:ℂ) : (EC 2605).toAffine.Point :=
  ∑ i:Fin 3,cmPoint m i

theorem cmPoint_well_defined (m:ℂ) (i:Fin 3) :
    cmPoint m i=0 ↔ arg 2605 (by decide) m (tau i)∈square.lattice :=
  point_zero_iff _ _ _

noncomputable def rationalMap :
    ((W 2605).toAffine.baseChange ℚ).Point →+ (EC 2605).toAffine.Point :=
  Point.baseChange (W':=(W 2605).toAffine) ℚ ℂ

theorem rationalMap_injective : Function.Injective rationalMap := by
  exact Point.map_injective (W':=(W 2605).toAffine) (Algebra.ofId ℚ ℂ)

#print axioms phi_pullback
#print axioms tau_pos
#print axioms tau_quadratic
#print axioms cmPoint_well_defined
#print axioms rationalMap_injective
end FearlessGeometry
