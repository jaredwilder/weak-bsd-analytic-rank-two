import LowOrderLower
/-! Pair-level unique-existence theorem and actual curve controls.
The uniqueness is unconditional; existence is not claimed universally. -/
namespace FearlessFrickeRigidity
open FearlessUniversalFricke FearlessPrimeFamily
open FearlessExplicit29 FearlessUniversalCloseV3
open FearlessCrossingCounterexample Complex
set_option maxHeartbeats 10000000

def valid (E:WeierstrassCurve ℚ) (z : ℝ × ℂ) : Prop :=
  0<z.1 ∧ FrickeLaw E z.1 z.2

theorem unique_if_exists (E:WeierstrassCurve ℚ)
    (h:∃ z,valid E z) : ∃! z,valid E z := by
  obtain ⟨⟨c,ε⟩,hc,hf⟩ := h
  refine ⟨(c,ε),⟨hc,hf⟩,?_⟩
  rintro ⟨d,η⟩ ⟨hd,hg⟩
  change 0<d at hd
  change FrickeLaw E d η at hg
  have he := scale_unique E d c hd hc η ε hg hf
  subst d
  exact Prod.ext rfl (sign_unique E c hc η ε hg hf)

theorem E29_unique : ∃! z, valid (W 29) z :=
  unique_if_exists _ ⟨(C,-1),Cpos,fricke⟩

theorem E29_no_wrong_scale (d:ℝ) (hd:0<d) (η:ℂ) (hne:d≠C) :
    ¬ FrickeLaw (W 29) d η := by
  intro h
  exact hne (scale_unique _ d C hd Cpos η (-1) h fricke)

theorem E29_no_wrong_sign :
    ¬ FrickeLaw (W 29) C 1 := by
  intro h
  have hh := sign_unique _ C Cpos 1 (-1) h fricke
  norm_num at hh

theorem E29_moments :
    moment (W 29) C 0=0 ∧ moment (W 29) C 1≠0 := by
  obtain ⟨L,r,hL,hr,_,hvan,hne⟩ :=
    fricke_finite_jets (W 29) C Cpos (-1) (by norm_num) fricke
  haveI : (W 29).IsElliptic := by
    change (⟨0,0,0,-((29:ℚ)^2),0⟩ : WeierstrassCurve ℚ).IsElliptic
    infer_instance
  have h := (FearlessPrimeOrder.order_unique (W 29) L r hL hr).mp E29_BSD
  rw [E29_rank] at h
  subst r
  exact ⟨hvan 0 (by decide),hne⟩

#print axioms unique_if_exists
#print axioms E29_unique
#print axioms E29_no_wrong_scale
#print axioms E29_no_wrong_sign
#print axioms E29_moments
end FearlessFrickeRigidity
