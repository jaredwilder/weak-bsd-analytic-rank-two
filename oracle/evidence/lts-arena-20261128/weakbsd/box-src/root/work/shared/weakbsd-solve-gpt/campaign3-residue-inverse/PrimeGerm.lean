import AnalyticTail
namespace Campaign3Inverse
open Complex Filter
open scoped Topology

theorem continued_prime_square_meromorphic
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : 11/12 < s.re) :
    MeromorphicAt (ContinuedPrimeSquare E L) s := by
  have hm := (hL.1 s).deriv.div (hL.1 s)
  have ht := (higher_tail_analytic E s hs).meromorphicAt
  exact hm.neg.sub ht

theorem central_prime_square_germ
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    MeromorphicAt (ContinuedPrimeSquare E L) 1 :=
  continued_prime_square_meromorphic E L hL 1 (by norm_num)

#print axioms continued_prime_square_meromorphic
#print axioms central_prime_square_germ
end Campaign3Inverse
