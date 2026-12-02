import FearlessUniversalCloseV3
import FearlessExplicit2605
namespace FearlessUniversalFrickeControls
open FearlessUniversalFricke FearlessUniversalCloseV3
open Complex Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000

theorem E2605_fricke : FrickeLaw (FearlessSquarefreeAnalytic.W 2605) FearlessExplicit2605.C (-1) := by
  intro t ht
  unfold heat
  rw [FearlessExplicit2605.heat_eq, FearlessExplicit2605.heat_eq,
    FearlessExplicit2605.real_FE t ht]
  push_cast
  ring

theorem E2605_finite_odd :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 2605).toAffine L ∧
      meromorphicOrderAt L 1=r ∧ (-1:ℂ)=(-1:ℂ)^r ∧
      (∀ j<r, moment (FearlessSquarefreeAnalytic.W 2605) FearlessExplicit2605.C j=0) ∧
      moment (FearlessSquarefreeAnalytic.W 2605) FearlessExplicit2605.C r≠0 :=
  fricke_finite_jets _ _ FearlessExplicit2605.Cpos (-1) (by norm_num) E2605_fricke

theorem prime_fricke (n:ℕ) (hn:n.Prime) (h4:n%4=1) :
    ∃ c:ℝ, 0<c ∧ FrickeLaw (FearlessPrimeFamily.W n) c (FearlessPrimeFamily.sign n:ℂ) := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ := FearlessPrimeFamily.family_pair n hn h4
  refine ⟨c,hc,?_⟩
  intro t ht
  have hh := P.h_feq t ht
  rw [hfg,hk,he] at hh
  rw [hf t ht,hf (1/t) (one_div_pos.mpr ht)] at hh
  simpa [one_div,smul_eq_mul] using hh

#print axioms E2605_fricke
#print axioms E2605_finite_odd
#print axioms prime_fricke
end FearlessUniversalFrickeControls
