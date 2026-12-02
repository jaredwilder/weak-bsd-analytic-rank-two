import FearlessSemiprimeFE
import FearlessClose2605Final
namespace FearlessSemiprimePair
open FearlessOddFamily FearlessSemiprimeFE FearlessSquarefreeAnalytic Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
theorem real_kernel_of_FE (n : ℕ) (hn : 1<n) (W E : WeierstrassCurve ℚ)
    (hfe : ∀ x:ℝ, 0<x → blockF (famS n) (famW n) (4*n) (1/x) =
      -(((2*((4*n:ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS n) (famW n) (4*n) ((2*((4*n:ℕ):ℝ)^2)*x))
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := FearlessEvenFE.En_qseries_positive n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    change blockF (famS n) (famW n) (4*n) y = _ at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := hfe x hx
    rw [key _ (by positivity), key _ (by positivity)] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = ((-(M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]

theorem real_kernel_dec (n : ℕ) (hn : 1<n) (W E : WeierstrassCurve ℚ)
    (hfe : ∀ x:ℝ, 0<x → blockF (famS n) (famW n) (4*n) (1/x) =
      -(((2*((4*n:ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS n) (famW n) (4*n) ((2*((4*n:ℕ):ℝ)^2)*x))
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, -⟩ := real_kernel_of_FE n hn W E hfe hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, hM, hκ, hc, ha, hFE, ?_, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hdec := (series_decay _ hb _ ha).const_mul_left κ
  refine hdec.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hser x hx).symm

#print axioms series_decay
theorem real_kernel_full (n : ℕ) (hn : 1<n) (W E : WeierstrassCurve ℚ)
    (hfe : ∀ x:ℝ, 0<x → blockF (famS n) (famW n) (4*n) (1/x) =
      -(((2*((4*n:ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS n) (famW n) (4*n) ((2*((4*n:ℕ):ℝ)^2)*x))
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, hFE, hdec, hser⟩ := real_kernel_dec n hn W E hfe hW hE hL
  refine ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, ?_, hFE, hdec, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  exact (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)

theorem family_pair (n : ℕ) (hn : 1<n) (h4 : n%4=1)
    (hsq : Squarefree n) (h3 : ¬3∣n)
    (hfe : ∀ x:ℝ, 0<x → blockF (famS n) (famW n) (4*n) (1/x) =
      -(((2*((4*n:ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS n) (famW n) (4*n) ((2*((4*n:ℕ):ℝ)^2)*x)) :
    ∃ (c : ℝ) (P : WeakFEPair ℂ), 0 < c ∧ P.g=P.f ∧ P.f₀=0 ∧ P.g₀=0 ∧
      P.k=2 ∧ P.ε=(-1:ℂ) ∧
      (∀ t : ℝ, 0 < t → P.f t = FearlessUniversalMellin.heat (W n) c t) ∧
      (∀ s : ℂ, 3/2 < s.re → P.Λ s * Gnorm (Complex.log (c:ℂ)) s = (W n).toAffine.LSeries s) := by
  have hW : ∀ m : ℕ, m ≠ 0 → (W n).LFunction m = jacobiSym (m:ℤ) n * E32Q.LFunction m :=
    FearlessSquarefreeCoeff.En_family_coeff_sqfree n h4 hsq h3
  have hL : ∀ m : ℕ, |(W n).LFunction m| ≤ (m:ℤ)^2 := by
    intro m
    exact_mod_cast FearlessGlobal.elliptic_coefficient_bound (W n) m
  obtain ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,hFE,hdec,hser⟩ :=
    real_kernel_full n hn (W n) E32Q hfe hW (fun m => E32_LFunction_eq_hc m) hL
  set u := Real.sqrt M
  have hu : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u*u=M := Real.mul_self_sqrt hM.le
  let F : ℝ → ℝ := fun t => κ⁻¹*Fr (u*t)
  have hcF : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    (hcont.comp (continuous_const.mul continuous_id).continuousOn (fun x hx => mul_pos hu hx))
  have hFEF (x : ℝ) (hx : 0 < x) : F (1/x)=(-1:ℝ)*x^2*F x := by
    have h := hFE (x/u) (by positivity)
    have e1 : 1/(x/u)=u*(1/x) := by field_simp
    have e2 : M*(x/u)=u*x := by rw [← huu]; field_simp
    have e3 : M*(x/u)^2=x^2 := by rw [← huu]; field_simp
    rw [e1,e2,e3] at h
    change κ⁻¹*Fr (u*(1/x)) = (-1:ℝ)*x^2*(κ⁻¹*Fr (u*x))
    rw [h]; ring
  have hdecF : F =O[atTop] (fun x => Real.exp (-(d*u)*x)) := by
    have h := (hdec.comp_tendsto (tendsto_id.const_mul_atTop hu)).const_mul_left κ⁻¹
    refine h.congr_left (fun _ => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp,id_eq]; ring_nf
  have he : (-1:ℝ) ≠ 0 := by norm_num
  let P := FearlessPrimeFamily.pair F (-1) he hcF hFEF (d*u) (by positivity) hdecF
  have hf (t : ℝ) (ht : 0 < t) : P.f t = FearlessUniversalMellin.heat (W n) c t := by
    change (F t:ℂ) = _
    have h := hser (u*t) (by positivity)
    have hF : F t = ∑' k : ℕ, ((W n).LFunction (k+1):ℝ) * Real.exp (-(c*(k+1)*t)) := by
      change κ⁻¹*Fr (u*t)=_
      rw [h,← mul_assoc,inv_mul_cancel₀ hκ,one_mul]
      refine tsum_congr fun k => ?_
      congr 2
      change -(c/u*(k+1)*(u*t)) = _
      field_simp
    rw [hF,Complex.ofReal_tsum]
    unfold FearlessUniversalMellin.heat
    push_cast
    rfl
  refine ⟨c,P,hc,rfl,rfl,rfl,rfl,by norm_num [P,FearlessPrimeFamily.pair],hf,?_⟩
  intro s hs
  rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
  have hmel : mellin P.f s = mellin (FearlessUniversalMellin.heat (W n) c) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hf t ht]
  rw [hmel]
  exact FearlessUniversalMellin.heat_match (W n) c hc s hs


#print axioms real_kernel_full
#print axioms family_pair
end FearlessSemiprimePair
