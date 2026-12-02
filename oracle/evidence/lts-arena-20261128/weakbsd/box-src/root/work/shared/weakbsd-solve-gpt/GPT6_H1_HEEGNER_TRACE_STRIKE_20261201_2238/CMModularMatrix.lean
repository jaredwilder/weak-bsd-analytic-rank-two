import GenuineCM31LevelTrace
import Mathlib
/-!
The first ACTUAL arithmetic-to-geometric interface for the three
level-N Heegner SL2 reductions: the transformed complex root of
Aτ²+Bτ+C is precisely the Möbius image of the corresponding SMALL
CM reduced root. The peer had proved only integer-form equivalence.
-/
namespace GPT6HardTrace
open Complex GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def r31 : ℂ := (Real.sqrt 31:ℂ)*I

theorem r31_sq : r31^2= -31 := by
  unfold r31
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.I_sq]
  norm_num

noncomputable def reducedTau : Fin 3 → ℂ :=
  ![(-1+r31)/2,(1+r31)/4,(-1+r31)/4]

def α : Fin 3→ℤ := ![300,61,9937]
def β : Fin 3→ℤ := ![-173,-239,9511]
def γ : Fin 3→ℤ := ![4937,7027,-17658]
def δ : Fin 3→ℤ := ![-2847,-27532,-16901]

/-- The actual matrix determinant 1, corresponding to the three
integer quadratic form reductions already certified independently. -/
theorem actual_CM31_three_SL2_determinants (i:Fin 3) :
  α i*δ i - β i*γ i = 1 := by
  fin_cases i <;> norm_num [α,β,γ,δ]

/-- The EXACT full-conductor CM root τ_i belongs to the SL2 orbit of
one of the three reduced form roots. This cross-domain identity was
missing in the purely arithmetic peer code. Cross-multiplied here to
avoid hiding a pole in a complex denominator. -/
theorem actual_CM31_tau_SL2_cross_identity (i:Fin 3) :
  ((γ i:ℂ)*reducedTau i+(δ i:ℂ))*tau i =
   (α i:ℂ)*reducedTau i+(β i:ℂ) := by
  fin_cases i
  all_goals dsimp [α,β,γ,δ,reducedTau,tau,heegnerA,heegnerB]
  all_goals norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,neg_neg]
  · change ((4937:ℂ)*((-1+r31)/2)-2847)*((26390863+r31)/(434305600:ℂ)) =
         (300:ℂ)*((-1+r31)/2)-173
    have he := r31_sq
    calc
      _ = ((4937:ℂ)*(r31^2+31)/868611200) +
          ((300:ℂ)*((-1+r31)/2)-173) := by ring
      _ = _ := by rw [he]; ring
  · change ((7027:ℂ)*((1+r31)/4)-27532)*((26390863+r31)/(3040139200:ℂ)) =
         (61:ℂ)*((1+r31)/4)-239
    have he := r31_sq
    calc
      _ = ((7027:ℂ)*(r31^2+31)/12160556800) +
          ((61:ℂ)*((1+r31)/4)-239) := by ring
      _ = _ := by rw [he]; ring
  · change ((-17658:ℂ)*((-1+r31)/4)-16901)*((-1710831537+r31)/(3040139200:ℂ)) =
         (9937:ℂ)*((-1+r31)/4)+9511
    have he := r31_sq
    calc
      _ = ((-17658:ℂ)*(r31^2+31)/12160556800) +
          ((9937:ℂ)*((-1+r31)/4)+9511) := by ring
      _ = _ := by rw [he]; ring

/-- The three reduced CM discriminant -31 roots are genuinely in H. -/
theorem reduced_CM31_tau_in_upper_half_plane (i:Fin 3) :
  0<(reducedTau i).im := by
  fin_cases i <;>
    simp [reducedTau,r31,Complex.div_im,Complex.mul_im,Complex.mul_re] <;>
    positivity

private theorem actual_CM31_gamma_nonzero (i:Fin 3) : (γ i:ℂ)≠0 := by
  fin_cases i <;> norm_num [γ]

/-- The modular denominator NEVER vanishes: actual upper-half-plane
roots, nonzero lower-left SL2 entries. -/
theorem actual_CM31_SL2_denominator_ne_zero (i:Fin 3) :
    (γ i:ℂ)*reducedTau i+(δ i:ℂ)≠0 := by
  intro he
  have him := congrArg Complex.im he
  have hzero : (γ i:ℝ)*(reducedTau i).im=0 := by
    simpa [Complex.mul_im,Complex.add_im] using him
  exact (mul_ne_zero
    (by exact_mod_cast (actual_CM31_gamma_nonzero i))
    (ne_of_gt (reduced_CM31_tau_in_upper_half_plane i))) hzero

/-- Stronger geometric bridge: the ACTUAL level 217152800 CM parameter
is exactly the fractional-linear SL2 transform of the reduced CM root.
No division by zero, no unknown matrices, and no numerical approximations.
This allows the already-correct arithmetic reduction to be used in a
modular transformation argument for the genuine Heegner-point geometry. -/
theorem actual_CM31_tau_is_SL2_mobius (i:Fin 3) :
  tau i = ((α i:ℂ)*reducedTau i+(β i:ℂ)) /
          ((γ i:ℂ)*reducedTau i+(δ i:ℂ)) := by
  apply (eq_div_iff (actual_CM31_SL2_denominator_ne_zero i)).mpr
  simpa only [mul_comm] using
    actual_CM31_tau_SL2_cross_identity i

#print axioms r31_sq
#print axioms actual_CM31_three_SL2_determinants
#print axioms actual_CM31_tau_SL2_cross_identity
#print axioms reduced_CM31_tau_in_upper_half_plane
#print axioms actual_CM31_SL2_denominator_ne_zero
#print axioms actual_CM31_tau_is_SL2_mobius
end GPT6HardTrace
