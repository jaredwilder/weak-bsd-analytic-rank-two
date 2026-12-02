import FearlessSemiprimeRank3
namespace FearlessExplicit2605
open FearlessSquarefreeAnalytic FearlessSemiprimeFE FearlessClose2605Final FearlessOddFamily Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def C : ℝ := 2*Real.pi/Real.sqrt (2*((4*2605:ℕ):ℝ)^2)
noncomputable def F (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((W 2605).LFunction (k+1):ℝ)*Real.exp (-(C*(k+1)*t))
theorem Cpos : 0<C := by unfold C; positivity

theorem heat_eq (t : ℝ) : FearlessUniversalMellin.heat (W 2605) C t = (F t:ℂ) := by
  unfold FearlessUniversalMellin.heat F
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

theorem real_FE (x : ℝ) (hx : 0<x) : F (1/x) = -x^2 * F x := by
  let M : ℝ := 2*((4*2605:ℕ):ℝ)^2
  let u := Real.sqrt M
  have hM : 0<M := by positivity
  have hu : 0<u := Real.sqrt_pos.mpr hM
  have huu : u*u=M := Real.mul_self_sqrt hM.le
  have hW : ∀ m : ℕ, m ≠ 0 → (W 2605).LFunction m = jacobiSym (m:ℤ) 2605 * E32Q.LFunction m :=
    FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide) squarefree_2605 (by decide)
  have key (t:ℝ) (ht:0<t) :
      blockF (famS 2605) (famW 2605) (4*2605) (u*t) =
      (1/((4*2605:ℕ):ℂ))*(F t:ℂ) := by
    have h := FearlessEvenFE.En_qseries_positive 2605 (by decide) (W 2605) E32Q hW
      (fun m => E32_LFunction_eq_hc m) (x:=t/u) (by positivity)
    have hmu : M*(t/u)=u*t := by rw [← huu]; field_simp
    change FearlessEvenFE.blockF _ _ _ (M*(t/u)) = _ at h
    rw [hmu] at h
    change blockF (famS 2605) (famW 2605) (4*2605) (u*t) = _ at h
    rw [h,← heat_eq]
    unfold FearlessUniversalMellin.heat
    apply congrArg (fun z : ℂ => (1/((4*2605:ℕ):ℂ))*z)
    apply tsum_congr
    intro k
    have he : -(2*Real.pi*(↑k+1)*(t/u)) = -(C*(↑k+1)*t) := by
      change -(2*Real.pi*(↑k+1)*(t/u)) = -(2*Real.pi/u*(↑k+1)*t)
      ring
    rw [he]
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 521) := ⟨by norm_num⟩
  have h := FearlessSemiprimeFE.kernel_FE 5 521 (by decide) (by decide) (by decide) (by decide) (x:=x/u) (by positivity)
  change blockF (famS 2605) (famW 2605) (4*2605) (1/(x/u)) =
    -((M:ℂ)*((x/u:ℝ):ℂ)^2)*blockF (famS 2605) (famW 2605) (4*2605) (M*(x/u)) at h
  have e1 : 1/(x/u)=u*(1/x) := by field_simp
  have e2 : M*(x/u)=u*x := by rw [← huu]; field_simp
  have e3 : M*(x/u)^2=x^2 := by rw [← huu]; field_simp
  rw [e1,e2,key _ (by positivity),key _ hx] at h
  have e3C := congrArg (fun z : ℝ => (z:ℂ)) e3
  push_cast at e3C
  rw [Complex.ofReal_div] at h
  rw [e3C] at h
  have h' : (F (1/x):ℂ) = -((x:ℂ)^2)*(F x:ℂ) := by
    have hn : ((4*2605:ℕ):ℂ) ≠ 0 := by norm_num
    linear_combination ((4*2605:ℕ):ℂ)*h
  exact_mod_cast h'

theorem coefficient_bound (k:ℕ) : |((W 2605).LFunction (k+1):ℝ)| ≤ ((k:ℝ)+1)^2 := by
  have h := FearlessGlobal.elliptic_coefficient_bound (W 2605) (k+1)
  push_cast at h
  exact h

theorem Fcont : ContinuousOn F (Ioi 0) :=
  series_contOn _ coefficient_bound C Cpos
theorem Fdec : F =O[atTop] (fun x => Real.exp (-C*x)) :=
  series_decay _ coefficient_bound C Cpos

noncomputable def P : WeakFEPair ℂ :=
  FearlessPrimeFamily.pair F (-1) (by norm_num) Fcont
    (fun x hx => by rw [real_FE x hx]; ring) C Cpos Fdec

theorem Pmatch (s : ℂ) (hs : 3/2<s.re) :
    P.Λ s * Gnorm (Complex.log (C:ℂ)) s = (W 2605).toAffine.LSeries s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
  have h : P.f = FearlessUniversalMellin.heat (W 2605) C := by
    funext t
    exact (heat_eq t).symm
  rw [h]
  exact FearlessUniversalMellin.heat_match _ _ Cpos s hs

#print axioms real_FE
#print axioms Pmatch
end FearlessExplicit2605
