import TriplePolynomial
import Mathlib
/-!
Full exact chord-and-tangent (not symbolic division-polynomial proxy)
identities for THREE times an actual nonsingular point of
E_a:y²=x³−a²x. This proves the numerically exact ninth-degree
polynomial is genuinely the x-coordinate of [3]Q.
-/
namespace GPT6OddPrimeDivision
open Polynomial
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

section Core
variable {K:Type*} [Field K] [CharZero K]

def tangentSlope (a u v:K) : K := (3*u^2-a^2)/(2*v)
def doubledX (a u v:K) : K := (tangentSlope a u v)^2-2*u
def doubledY (a u v:K) : K := (tangentSlope a u v)*(u-doubledX a u v)-v

def chordSlope (a u v:K) : K :=
   (doubledY a u v-v)/(doubledX a u v-u)
def tripledX (a u v:K) : K :=
   (chordSlope a u v)^2-u-doubledX a u v

theorem tangent_slope_integral (a u v:K) (hv:v≠0) :
  (2*v)*tangentSlope a u v = 3*u^2-a^2 := by
  dsimp [tangentSlope]
  field_simp [hv]

theorem doubled_difference_polynomial (a u v:K) (hv:v≠0)
    (hcurve:v^2=curveValue a u) :
  (doubledX a u v-u)*(4*v^2) = -ψ₃ a u := by
  have hpol : (3*u^2-a^2)^2-12*u*v^2+ψ₃ a u=0 := by
    dsimp [ψ₃,curveValue] at *
    linear_combination (-12*u)*hcurve
  calc
   (doubledX a u v-u)*(4*v^2) =
     (3*u^2-a^2)^2-12*u*v^2 := by
       dsimp [doubledX,tangentSlope]
       field_simp [hv]
       ring
   _ = -ψ₃ a u := by linear_combination hpol

theorem doubled_x_minus_u_ne_zero (a u v:K) (hv:v≠0)
    (hcurve:v^2=curveValue a u) (hψ:ψ₃ a u≠0) :
    doubledX a u v-u≠0 := by
  intro h
  have hh := doubled_difference_polynomial a u v hv hcurve
  rw [h,zero_mul] at hh
  exact hψ (neg_eq_zero.mp hh.symm)

theorem chord_slope_polynomial (a u v:K) (hv:v≠0)
    (hcurve:v^2=curveValue a u) (hψ:ψ₃ a u≠0) :
  chordSlope a u v =
    -tangentSlope a u v + 8*v^3/(ψ₃ a u) := by
  let Δ := doubledX a u v-u
  let t := tangentSlope a u v
  have hΔ : Δ≠0 := doubled_x_minus_u_ne_zero a u v hv hcurve hψ
  have hd : Δ*(4*v^2) = -ψ₃ a u :=
    doubled_difference_polynomial a u v hv hcurve
  have hdiv : (chordSlope a u v)*Δ = doubledY a u v-v := by
    change ((doubledY a u v-v)/Δ)*Δ = doubledY a u v-v
    exact div_mul_cancel₀ _ hΔ
  have hshift : (chordSlope a u v+t)*Δ = -2*v := by
    calc
      (chordSlope a u v+t)*Δ = chordSlope a u v*Δ+t*Δ := by ring
      _ = doubledY a u v-v+t*Δ := by rw [hdiv]
      _ = -2*v := by dsimp [doubledY,Δ,t]; ring
  have hh : (chordSlope a u v+t)*(ψ₃ a u)=8*v^3 := by
    calc
      (chordSlope a u v+t)*(ψ₃ a u) =
        -((chordSlope a u v+t)*(Δ*(4*v^2))) := by rw [hd]; ring
      _ = -(((chordSlope a u v+t)*Δ)*(4*v^2)) := by ring
      _ = -((-2*v)*(4*v^2)) := by rw [hshift]
      _ = 8*v^3 := by ring
  have he : chordSlope a u v+t = 8*v^3/(ψ₃ a u) :=
    (eq_div_iff hψ).mpr hh
  dsimp [t] at *
  linear_combination he

theorem tripled_x_times_psi_square (a u v:K) (hv:v≠0)
    (hcurve:v^2=curveValue a u) (hψ:ψ₃ a u≠0) :
  (tripledX a u v)*(ψ₃ a u)^2 =
   u*(ψ₃ a u)^2-8*(3*u^2-a^2)*v^2*(ψ₃ a u)+64*v^6 := by
  let t := tangentSlope a u v
  let r := ψ₃ a u
  have ht := tangent_slope_integral a u v hv
  have hm := chord_slope_polynomial a u v hv hcurve hψ
  dsimp [t,r] at *
  unfold tripledX
  rw [hm]
  dsimp [doubledX]
  have he :
    (-tangentSlope a u v + 8*v^3/(ψ₃ a u))^2-u-
      ((tangentSlope a u v)^2-2*u) =
      u - 16*tangentSlope a u v*v^3/(ψ₃ a u) +
          64*v^6/(ψ₃ a u)^2 := by ring
  rw [he]
  field_simp [hψ]
  linear_combination (-8*v^2*(ψ₃ a u))*ht

theorem tripling_polynomial_identity (a u v:K)
  (hcurve:v^2=curveValue a u) :
  φ₃ a u = u*(ψ₃ a u)^2-8*(3*u^2-a^2)*v^2*(ψ₃ a u)+64*v^6 := by
  have he : φ₃ a u = u*(ψ₃ a u)^2-
    8*(3*u^2-a^2)*(curveValue a u)*(ψ₃ a u) +
    64*(curveValue a u)^3 := by
      dsimp [φ₃,ψ₃,curveValue]
      ring
  rw [he,←hcurve]
  ring

/-- The actual genuine tripling x-formula from ordinary elliptic
chord-and-tangent algebra, not a division polynomial assumption. -/
theorem tripledX_true_division_polynomial (a u v:K) (hv:v≠0)
    (hcurve:v^2=curveValue a u) (hψ:ψ₃ a u≠0) :
  tripledX a u v = φ₃ a u/(ψ₃ a u)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hψ)).mpr
  rw [tripled_x_times_psi_square a u v hv hcurve hψ]
  exact (tripling_polynomial_identity a u v hcurve).symm

#print axioms doubled_difference_polynomial
#print axioms chord_slope_polynomial
#print axioms tripledX_true_division_polynomial
end Core
end GPT6OddPrimeDivision
