import RankCrossingRoute
namespace FearlessExplicit29
open FearlessPrimeFamily FearlessOddFamily Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def C : ℝ := 2*Real.pi/Real.sqrt (2*((4*29:ℕ):ℝ)^2)
noncomputable def F (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((W 29).LFunction (k+1):ℝ)*Real.exp (-(C*(k+1)*t))
theorem Cpos : 0<C := by unfold C; positivity

theorem heat_eq (t : ℝ) : FearlessUniversalMellin.heat (W 29) C t = (F t:ℂ) := by
  unfold FearlessUniversalMellin.heat F
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

theorem real_FE (x : ℝ) (hx : 0<x) : F (1/x) = -x^2 * F x := by
  let M : ℝ := 2*((4*29:ℕ):ℝ)^2
  let u := Real.sqrt M
  have hM : 0<M := by positivity
  have hu : 0<u := Real.sqrt_pos.mpr hM
  have huu : u*u=M := Real.mul_self_sqrt hM.le
  have hW : ∀ m : ℕ, m ≠ 0 → (W 29).LFunction m = jacobiSym (m:ℤ) 29 * E32Q.LFunction m :=
    FearlessPrimeCoeff.En_coeff_match 29 (by decide) (by decide)
  have key (t:ℝ) (ht:0<t) :
      blockF (famS 29) (famW 29) (4*29) (u*t) =
      (1/((4*29:ℕ):ℂ))*(F t:ℂ) := by
    have h := FearlessOddFamily.En_qseries_L 29 (by decide) (W 29) E32Q hW
      (fun m => E32_LFunction_eq_hc m) (x:=t/u) (by positivity)
    have hmu : M*(t/u)=u*t := by rw [← huu]; field_simp
    change FearlessOddFamily.blockF _ _ _ (M*(t/u)) = _ at h
    rw [hmu] at h
    change blockF (famS 29) (famW 29) (4*29) (u*t) = _ at h
    rw [h,← heat_eq]
    unfold FearlessUniversalMellin.heat
    apply congrArg (fun z : ℂ => (1/((4*29:ℕ):ℂ))*z)
    apply tsum_congr
    intro k
    have he : -(2*Real.pi*(↑k+1)*(t/u)) = -(C*(↑k+1)*t) := by
      change -(2*Real.pi*(↑k+1)*(t/u)) = -(2*Real.pi/u*(↑k+1)*t)
      ring
    rw [he]
  have h := FearlessOddFamily.fam_kernel_FE_v8 29 (by decide) (x:=x/u) (by positivity)
  change blockF (famS 29) (famW 29) (4*29) (1/(x/u)) =
    -((M:ℂ)*((x/u:ℝ):ℂ)^2)*blockF (famS 29) (famW 29) (4*29) (M*(x/u)) at h
  have e1 : 1/(x/u)=u*(1/x) := by field_simp
  have e2 : M*(x/u)=u*x := by rw [← huu]; field_simp
  have e3 : M*(x/u)^2=x^2 := by rw [← huu]; field_simp
  rw [e1,e2,key _ (by positivity),key _ hx] at h
  have e3C := congrArg (fun z : ℝ => (z:ℂ)) e3
  push_cast at e3C
  rw [Complex.ofReal_div] at h
  rw [e3C] at h
  have h' : (F (1/x):ℂ) = -((x:ℂ)^2)*(F x:ℂ) := by
    have hn : ((4*29:ℕ):ℂ) ≠ 0 := by norm_num
    linear_combination ((4*29:ℕ):ℂ)*h
  exact_mod_cast h'

theorem fricke : FearlessUniversalFricke.FrickeLaw (W 29) C (-1) := by
  intro t ht
  unfold FearlessUniversalFricke.heat
  rw [heat_eq,heat_eq,real_FE t ht]
  push_cast
  ring
#print axioms fricke
end FearlessExplicit29
