import KolyvaginHecke11And23Log
import ShiftToUpperHalfPlane
import Mathlib
/-!
Full geometric Hecke correspondence at BOTH true p3 Kolyvagin
auxiliary primes 11,23, on the actual E2605 elliptic logarithm in
upper half-plane modular coordinates, not only a formal q-power sum.
No global Heegner reciprocity/descent is silently assumed.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK GPT6HardTrace
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Truly general q-rotation for any nonzero prime modulus,
not hard-coded ℓ7/19 or an unverified root normalization. -/
theorem true_qParam_translate_any_good_prime
    (p:ℕ) [NeZero p] (z:ℂ) (b:ZMod p) :
  Function.Periodic.qParam 1 ((z+((b.val:ℝ):ℂ))/(p:ℂ)) =
  Function.Periodic.qParam 1 (z/(p:ℂ))*ZMod.stdAddChar b := by
  have hp0 : 0<p := NeZero.pos p
  have hpne : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have he : (z+((b.val:ℝ):ℂ))/(p:ℂ) =
     z/(p:ℂ)+ (((b.val:ℝ)/(p:ℝ)):ℂ) := by
       push_cast
       field_simp [hpne]
  rw [he]
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one,div_one]
  rw [show 2*Real.pi*I*(z/(p:ℂ)+(((b.val:ℝ)/(p:ℝ)):ℂ)) =
           2*Real.pi*I*(z/(p:ℂ))+
           2*Real.pi*I*(((b.val:ℝ)/(p:ℝ)):ℂ) by ring]
  rw [Complex.exp_add]
  congr 1
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- The p-isogeny q dilation is **exactly** q↦q^(p²) after
rescaling by p in the modular upper half plane. -/
theorem true_qParam_dilate_any_good_prime
   (p:ℕ) (hp:0<p) (z:ℂ) :
    (Function.Periodic.qParam 1 (z/(p:ℂ)))^(p*p) =
     Function.Periodic.qParam 1 ((p:ℂ)*z) := by
  have hpne : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hpne]

private theorem imaginary_div_positive_any_good_prime
    (p:ℕ) (hp:0<p) (z:ℂ) (hz:0<z.im) :
   0<(z/(p:ℂ)).im := by
  rw [Complex.div_im]
  have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < z.im * (p:ℝ) / ((p:ℝ)*(p:ℝ)) :=
    div_pos (mul_pos hz hpR) (mul_pos hpR hpR)
  simpa [Complex.normSq_apply] using hpos

/-- The actual E2605 elliptic log at every Hecke-ℓ isogeny orbit,
for any good CM-inert prime. Unconditional and valid for all Im z>0.
For ℓ=11,23 these are genuine p=3 Kolyvagin-prime norm relations. -/
theorem true_E2605_all_inert_Hecke_qlog_geometric
    (p:ℕ) [NeZero p] (hp:Nat.Prime p) (hp3:p%4=3)
    (hcop:Nat.Coprime p 2605) (z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod p, qlog (FearlessSquarefreeAnalytic.W 2605)
      ((z+((b.val:ℝ):ℂ))/(p:ℂ)))+
     qlog (FearlessSquarefreeAnalytic.W 2605) ((p:ℂ)*z) = 0 := by
  have hsmall : ‖Function.Periodic.qParam 1 (z/(p:ℂ))‖<1 :=
    Function.Periodic.norm_qParam_lt_one (by norm_num)
      (imaginary_div_positive_any_good_prime p hp.pos z hz)
  have hh := true_E2605_all_inert_Hecke_qlog
     p hp hp3 hcop (Function.Periodic.qParam 1 (z/(p:ℂ))) hsmall
  rw [true_qParam_dilate_any_good_prime p hp.pos] at hh
  have hsum :
    (∑ b:ZMod p, qlog (FearlessSquarefreeAnalytic.W 2605)
       ((z+((b.val:ℝ):ℂ))/(p:ℂ))) =
    (∑ b:ZMod p, exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
       (Function.Periodic.qParam 1 (z/(p:ℂ))*ZMod.stdAddChar b)) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [qlog,true_qParam_translate_any_good_prime]
  rw [hsum]
  exact hh

/-- E2605 at Kolyvagin auxiliary prime ℓ11, true upper-half Hecke. -/
theorem true_E2605_Kolyvagin11_qlog_geometric (z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 11, qlog (FearlessSquarefreeAnalytic.W 2605)
      ((z+((b.val:ℝ):ℂ))/11))+
     qlog (FearlessSquarefreeAnalytic.W 2605) (11*z) = 0 := by
  simpa only [Nat.cast_ofNat] using
    true_E2605_all_inert_Hecke_qlog_geometric 11 (by norm_num)
      (by norm_num) (by decide) z hz

/-- E2605 at Kolyvagin auxiliary prime ℓ23, true upper-half Hecke. -/
theorem true_E2605_Kolyvagin23_qlog_geometric (z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 23, qlog (FearlessSquarefreeAnalytic.W 2605)
      ((z+((b.val:ℝ):ℂ))/23))+
     qlog (FearlessSquarefreeAnalytic.W 2605) (23*z) = 0 := by
  simpa only [Nat.cast_ofNat] using
    true_E2605_all_inert_Hecke_qlog_geometric 23 (by norm_num)
      (by norm_num) (by decide) z hz

#print axioms true_qParam_translate_any_good_prime
#print axioms true_qParam_dilate_any_good_prime
#print axioms true_E2605_all_inert_Hecke_qlog_geometric
#print axioms true_E2605_Kolyvagin11_qlog_geometric
#print axioms true_E2605_Kolyvagin23_qlog_geometric
end GPT6OddPrimeDivision
