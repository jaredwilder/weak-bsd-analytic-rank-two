import Twist80755Kernel
import OddSquarefreeAnalytic
import FearlessClose2605Final
import FearlessUniversalFricke
namespace GPT62AuxTwist
open FearlessSquarefreeAnalytic FearlessSemiprimeFE FearlessClose2605Final FearlessOddFamily Complex Filter Set Asymptotics MeasureTheory
open scoped Topology

theorem squarefree_80755 : Squarefree (80755:ℕ) := by
  rw [show (80755:ℕ) = 2605*31 by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, FearlessClose2605Final.squarefree_2605, (by norm_num : Nat.Prime 31).squarefree⟩
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def C : ℝ := 2*Real.pi/Real.sqrt (2*((4*80755:ℕ):ℝ)^2)
noncomputable def F (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((W 80755).LFunction (k+1):ℝ)*Real.exp (-(C*(k+1)*t))
theorem Cpos : 0<C := by unfold C; positivity

theorem heat_eq (t : ℝ) : FearlessUniversalMellin.heat (W 80755) C t = (F t:ℂ) := by
  unfold FearlessUniversalMellin.heat F
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

theorem real_FE (x : ℝ) (hx : 0<x) : F (1/x) = x^2 * F x := by
  let M : ℝ := 2*((4*80755:ℕ):ℝ)^2
  let u := Real.sqrt M
  have hM : 0<M := by positivity
  have hu : 0<u := Real.sqrt_pos.mpr hM
  have huu : u*u=M := Real.mul_self_sqrt hM.le
  have hW : ∀ m : ℕ, m ≠ 0 → (W 80755).LFunction m = jacobiSym (m:ℤ) 80755 * E32Q.LFunction m :=
    coeff_odd_squarefree 80755 (by decide) squarefree_80755 (by decide)
  have key (t:ℝ) (ht:0<t) :
      blockF (famS 80755) (famW 80755) (4*80755) (u*t) =
      (1/((4*80755:ℕ):ℂ))*(F t:ℂ) := by
    have h := FearlessEvenFE.En_qseries_positive 80755 (by decide) (W 80755) E32Q hW
      (fun m => E32_LFunction_eq_hc m) (x:=t/u) (by positivity)
    have hmu : M*(t/u)=u*t := by rw [← huu]; field_simp
    change FearlessEvenFE.blockF _ _ _ (M*(t/u)) = _ at h
    rw [hmu] at h
    change blockF (famS 80755) (famW 80755) (4*80755) (u*t) = _ at h
    rw [h,← heat_eq]
    unfold FearlessUniversalMellin.heat
    apply congrArg (fun z : ℂ => (1/((4*80755:ℕ):ℂ))*z)
    apply tsum_congr
    intro k
    have he : -(2*Real.pi*(↑k+1)*(t/u)) = -(C*(↑k+1)*t) := by
      change -(2*Real.pi*(↑k+1)*(t/u)) = -(2*Real.pi/u*(↑k+1)*t)
      ring
    rw [he]
  have h := kernel_FE_80755 (x:=x/u) (by positivity)
  change blockF (famS 80755) (famW 80755) (4*80755) (1/(x/u)) =
    ((M:ℂ)*((x/u:ℝ):ℂ)^2)*blockF (famS 80755) (famW 80755) (4*80755) (M*(x/u)) at h
  have e1 : 1/(x/u)=u*(1/x) := by field_simp
  have e2 : M*(x/u)=u*x := by rw [← huu]; field_simp
  have e3 : M*(x/u)^2=x^2 := by rw [← huu]; field_simp
  rw [e1,e2,key _ (by positivity),key _ hx] at h
  have e3C := congrArg (fun z : ℝ => (z:ℂ)) e3
  push_cast at e3C
  rw [Complex.ofReal_div] at h
  rw [e3C] at h
  have h' : (F (1/x):ℂ) = ((x:ℂ)^2)*(F x:ℂ) := by
    have hn : ((4*80755:ℕ):ℂ) ≠ 0 := by norm_num
    linear_combination ((4*80755:ℕ):ℂ)*h
  exact_mod_cast h'


theorem actual_fricke : FearlessUniversalFricke.FrickeLaw (W 80755) C 1 := by
  intro t ht
  change FearlessUniversalMellin.heat (W 80755) C (1/t) = 1 * (t:ℂ)^2 * FearlessUniversalMellin.heat (W 80755) C t
  rw [heat_eq,heat_eq,real_FE t ht]
  push_cast
  ring

#print axioms squarefree_80755
#print axioms real_FE
#print axioms actual_fricke
end GPT62AuxTwist
