import E34TrueCMThetaFCoef
import FearlessUniversalMellin
import FearlessEvenFamily
import Mathlib
/-!
The real original E34 Hasse-Weil heat series is EXACTLY a finite
χ136-weighted combination of genuine CM Gaussian theta blocks.
Previously the generic theta family needed prime n≡1 (mod8),
which does NOT cover n=34. Our new exact coefficient theorem
closes this concrete even-composite arithmetic obstruction.
-/
namespace E34Local2
open FearlessEvenFE FearlessUniversalMellin E34ManinCertificate Complex
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

private theorem actualE34_hcQ_coefficient (m:ℕ)(hm:m≠0):
 ((FearlessSquarefreeCoeff.EnQ 34).LFunction m:ℂ) =
  (trueChi136Int m:ℂ)*hcQ m := by
  rw [true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist m hm]
  rw [FearlessEvenFE.hcQ_eq_hcE]
  rw [E32_LFunction_eq_hc]
  push_cast
  rfl

private theorem trueCMCoeff136_zero : trueCMCoeff136 0=0 := by
  unfold trueCMCoeff136
  rw [if_pos (by decide)]
  have hz : trueChi136Int 0 = 0 := by decide +kernel
  rw [hz]
  simp

/-- The TRUE discriminant136 weighted Gaussian theta kernel is
literally the original E34 native q-series, up to 1/136 scaling.
No unknown modular form, no conditional coefficient assumption.
-/
theorem true_E34_theta_kernel_equals_native_heat_series
 {x:ℝ}(hx:0<x):
 trueCMTheta136 (2*(136:ℝ)^2*x) =
   (1/(136:ℂ))*
     ∑' k:ℕ, ((FearlessSquarefreeCoeff.EnQ 34).LFunction (k+1):ℂ) *
       Real.exp (-(2*Real.pi*(k+1)*x)) := by
  unfold trueCMTheta136
  have hNreal : (2*(136:ℝ)^2*x) =
      (2*((4*34:ℕ):ℝ)^2*x) := by norm_num
  rw [hNreal]
  rw [blockF_qseries _ _ _ (by decide) hx]
  have hodd:∀m:ℕ,m%2=1→
    cFof (famS 34) trueCMWeight136 (4*34) m=0 :=
    fun m hm => cFof_odd _ _ _ m hm
  have hzero:cFof (famS 34) trueCMWeight136 (4*34) 0=0 := by
    rw [true_E34_CM_theta_Fourier_coefficient]
    exact trueCMCoeff136_zero
  set f:ℕ→ℂ := fun m => cFof (famS 34) trueCMWeight136 (4*34) m *
       Real.exp (-(Real.pi*m*x)) with hf
  have hinj : Function.Injective (fun k:ℕ => 2*k) := by
    intro a b h
    simpa using h
  have hsupp2:Function.support f ⊆ Set.range (fun k:ℕ=>2*k) := by
    intro m hm
    by_cases hEven : m%2=0
    · refine ⟨m/2, by dsimp; omega⟩
    · have hOdd:m%2=1 := by omega
      exfalso
      apply hm
      simp only [hf]
      rw [hodd m hOdd,zero_mul]
  rw [← hinj.tsum_eq hsupp2]
  have hsupps:Function.support (fun k:ℕ=> f (2*k)) ⊆ Set.range Nat.succ := by
    intro k hk
    rcases k with _ | k
    · exfalso
      apply hk
      simp only [hf,mul_zero,Nat.cast_zero]
      rw [hzero,zero_mul]
    · exact ⟨k,rfl⟩
  rw [←Nat.succ_injective.tsum_eq hsupps,←tsum_mul_left]
  refine tsum_congr fun k=>?_
  simp only [hf]
  rw [true_E34_CM_theta_Fourier_coefficient,
      show 2*Nat.succ k=2*(k+1) from rfl]
  unfold trueCMCoeff136
  rw [if_pos (by omega),show 2*(k+1)/2=k+1 by omega]
  have hc:=actualE34_hcQ_coefficient (k+1) (by omega)
  rw [show (trueChi136Int (k+1):ℂ)*hcQ (k+1) =
      ((FearlessSquarefreeCoeff.EnQ 34).LFunction (k+1):ℂ) from hc.symm]
  push_cast
  field_simp

/-- A sharp reformulation directly in Mathlib's *original* heat
function, not an informal Fourier function. -/
theorem true_E34_CM_theta_is_actual_HasseWeil_heat
 {x:ℝ}(hx:0<x):
  (136:ℂ)*trueCMTheta136 (2*(136:ℝ)^2*x) =
    FearlessUniversalMellin.heat (FearlessSquarefreeCoeff.EnQ 34)
      (2*Real.pi) x := by
  rw [true_E34_theta_kernel_equals_native_heat_series hx]
  unfold FearlessUniversalMellin.heat
  have hN:(136:ℂ)≠0:=by norm_num
  rw [←mul_assoc]
  field_simp
  apply tsum_congr
  intro k
  congr 1
  congr 1
  ring

#print axioms true_E34_theta_kernel_equals_native_heat_series
#print axioms true_E34_CM_theta_is_actual_HasseWeil_heat
end
end E34Local2
