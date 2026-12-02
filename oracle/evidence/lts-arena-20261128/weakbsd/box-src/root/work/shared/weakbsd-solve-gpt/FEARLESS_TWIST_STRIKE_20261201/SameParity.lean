import TwistBlind
/-! Stronger obstruction: the negative Fricke sign does not distinguish
two different ranks with identical unramified squared coefficients. -/
namespace FearlessTwist
open FearlessSquarefreeAnalytic FearlessUniversalFricke
set_option maxHeartbeats 10000000

theorem W29_eq : W 29=FearlessPrimeFamily.W 29 := by
  norm_num [FearlessSquarefreeCoeff.EnQ,FearlessPrimeCoeff.EnQ]

theorem rank29 : Module.finrank ℤ (W 29).toAffine.Point=1 := by
  rw [W29_eq]
  exact FearlessCrossingCounterexample.E29_rank

theorem fricke29 : FrickeLaw (W 29) FearlessExplicit29.C (-1) := by
  rw [W29_eq]
  exact FearlessExplicit29.fricke

theorem fricke2605 : FrickeLaw (W 2605) FearlessExplicit2605.C (-1) := by
  intro t ht
  change FearlessUniversalMellin.heat (W 2605) FearlessExplicit2605.C (1/t) =
    (-1:ℂ)*(t:ℂ)^2*FearlessUniversalMellin.heat (W 2605) FearlessExplicit2605.C t
  rw [FearlessExplicit2605.heat_eq,FearlessExplicit2605.heat_eq,FearlessExplicit2605.real_FE t ht]
  push_cast
  ring

theorem same_unramified_squares_29_2605 (m:ℕ) (hm:m≠0)
    (h29:m.Coprime 29) (h2605:m.Coprime 2605) :
    (W 29).LFunction m ^ 2 = (W 2605).LFunction m ^ 2 :=
  same_square 29 2605 m (by decide) (by decide)
    (Nat.Prime.squarefree (by decide : Nat.Prime 29)) FearlessClose2605Final.squarefree_2605
    (by decide) (by decide) hm h29 h2605

noncomputable def masked (E:WeierstrassCurve ℚ) (m:ℕ) : ℤ :=
  if m≠0 ∧ m.Coprime 29 ∧ m.Coprime 2605 then E.LFunction m ^ 2 else 0

theorem masked_eq : masked (W 29)=masked (W 2605) := by
  funext m
  unfold masked
  split_ifs with h
  · exact same_unramified_squares_29_2605 m h.1 h.2.1 h.2.2
  · rfl

theorem no_squared_rank_decoder (decoder:(ℕ→ℤ)→ℂ→ℕ) :
    ¬ (decoder (masked (W 29)) (-1)=Module.finrank ℤ (W 29).toAffine.Point ∧
       decoder (masked (W 2605)) (-1)=Module.finrank ℤ (W 2605).toAffine.Point) := by
  rintro ⟨h1,h2⟩
  rw [masked_eq,rank29] at h1
  rw [rank2605] at h2
  omega

theorem same_sign_spectrum_rank_gap :
    (∃ c>0,FrickeLaw (W 29) c (-1)) ∧
    (∃ c>0,FrickeLaw (W 2605) c (-1)) ∧
    masked (W 29)=masked (W 2605) ∧
    Module.finrank ℤ (W 29).toAffine.Point=1 ∧
    Module.finrank ℤ (W 2605).toAffine.Point=3 :=
  ⟨⟨_,FearlessExplicit29.Cpos,fricke29⟩,
    ⟨_,FearlessExplicit2605.Cpos,fricke2605⟩,masked_eq,rank29,rank2605⟩

#print axioms rank29
#print axioms fricke29
#print axioms fricke2605
#print axioms same_unramified_squares_29_2605
#print axioms masked_eq
#print axioms no_squared_rank_decoder
#print axioms same_sign_spectrum_rank_gap
end FearlessTwist
