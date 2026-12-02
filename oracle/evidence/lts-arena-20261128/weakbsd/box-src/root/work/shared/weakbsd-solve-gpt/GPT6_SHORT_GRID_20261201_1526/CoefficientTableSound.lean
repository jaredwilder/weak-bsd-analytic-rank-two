import CMTableGate21
/-!
General mathematical result: a sparse polynomial list can be checked
by finitely many coefficient identities, with NO hidden permutation,
duplicate-exponent or positivity assumptions. Exact list terms may
have repeated exponents; coeffMassAt sums all weights at each degree.
No Python data is trusted.

This turns ExactE2605CMCoefficientTable (21-node full proof missing)
into a single all-index finite integer coefficient check plus two
elementary support checks. Once the integer check is kernel-proved
using fast genuine 1D CM coefficient arithmetic, every 21-cell
real Fourier inequality is already discharged by CMTableGate21.
-/
namespace GPT6ShortGrid
open GPT6SignedBridge GPT6FixedPoint Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def coeffMassAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (degree,weight)::ws, n =>
      (if degree=n then weight else 0)+coeffMassAt ws n

theorem sparse_coefficient_mass_reconstruct
    (T : Finset ℕ) (terms : List (ℕ × ℕ))
    (hSupport : ∀ p ∈ terms, p.1 ∈ T) (q:ℝ) :
    (∑ n ∈ T, (coeffMassAt terms n:ℝ)*q^n) =
       evaluateTerms terms q := by
  induction terms with
  | nil => simp [coeffMassAt,evaluateTerms]
  | cons h tail ih =>
      rcases h with ⟨degree,weight⟩
      have hh : degree∈T := hSupport (degree,weight) (by simp)
      have hRest : ∀ p ∈ tail, p.1∈T := by
        intro p hp
        exact hSupport p (by simp [hp])
      have hInd := ih hRest
      have hSingle :
          (∑ n∈T, (((if degree=n then weight else 0):ℕ):ℝ)*q^n) =
            (weight:ℝ)*q^degree := by
        calc
          _ = ∑ n∈T, if n=degree then (weight:ℝ)*q^n else 0 := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases h : degree=n
            · subst n; simp
            · have h': n≠degree := Ne.symm h
              simp [h,h']
          _ = (weight:ℝ)*q^degree := by
            rw [Finset.sum_ite_eq']
            simp [hh]
      simp only [evaluateTerms,List.map_cons,List.sum_cons,coeffMassAt,
        Nat.cast_add, add_mul]
      rw [Finset.sum_add_distrib, hSingle,hInd]
      rfl

theorem actual_CM_full_sparse_polynomial_from_coefficient_checks
    (hPosSupport :
       ∀ p ∈ decodeGaps 1 posHornerWeights, p.1 ∈ GPT6CM.eligible 100000)
    (hNegSupport :
       ∀ p ∈ decodeGaps 9 negHornerWeights, p.1 ∈ GPT6CM.eligible 100000)
    (hPosCoeff : ∀ n∈ GPT6CM.eligible 100000,
       GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n =
          ((coeffMassAt (decodeGaps 1 posHornerWeights) n:ℕ):ℝ))
    (hNegCoeff : ∀ n∈ GPT6CM.eligible 100000,
       GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n =
          ((coeffMassAt (decodeGaps 9 negHornerWeights) n:ℕ):ℝ)) :
    ExactE2605CMCoefficientTable := by
  intro q
  constructor
  · rw [show
      (∑ n ∈ GPT6CM.eligible 100000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n*q^n) =
      (∑ n ∈ GPT6CM.eligible 100000,
        (coeffMassAt (decodeGaps 1 posHornerWeights) n:ℝ)*q^n) from by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hPosCoeff n hn]]
    exact sparse_coefficient_mass_reconstruct _ _ hPosSupport q
  · rw [show
      (∑ n ∈ GPT6CM.eligible 100000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n*q^n) =
      (∑ n ∈ GPT6CM.eligible 100000,
        (coeffMassAt (decodeGaps 9 negHornerWeights) n:ℝ)*q^n) from by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hNegCoeff n hn]]
    exact sparse_coefficient_mass_reconstruct _ _ hNegSupport q

#print axioms sparse_coefficient_mass_reconstruct
#print axioms actual_CM_full_sparse_polynomial_from_coefficient_checks
end GPT6ShortGrid
