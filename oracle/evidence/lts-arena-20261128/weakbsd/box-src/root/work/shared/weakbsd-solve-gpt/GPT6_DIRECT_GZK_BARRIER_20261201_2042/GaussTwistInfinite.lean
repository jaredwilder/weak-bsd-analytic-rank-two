import GaussTwistFinite
import Mathlib
/-!
MAIN q-expansion ATTACK: the FULL (INFINITE) L-series coefficient twist,
not a truncated approximation. Exact Fourier expansion of primitive
Dirichlet-twisted modular forms as *finite sum* of translates of the
original low-level q series. No modular parametrization or GZK assumed.
-/
namespace GPT6HardGZK
open DirichletCharacter AddChar Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

/-- The nonzero n-th coefficient twisting formula, proved for every
individual n including all nonunits. -/
theorem primitive_twist_single_coefficient
    {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    (hχ:IsPrimitive χ) (c:ℕ→ℂ) (q:ℂ) (n:ℕ) :
  (∑ b:ZMod N, χ b * (c n * (q * ZMod.stdAddChar b)^n)) =
   gaussSum χ ZMod.stdAddChar * ((c n * χ⁻¹ (n:ZMod N)) * q^n) := by
  calc
    (∑ b:ZMod N, χ b * (c n * (q * ZMod.stdAddChar b)^n)) =
       (c n * q^n) * (∑ b:ZMod N, χ b * (ZMod.stdAddChar b)^n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [mul_pow]
      ring
    _ = (c n*q^n)*(χ⁻¹ (n:ZMod N) * gaussSum χ ZMod.stdAddChar) := by
      rw [primitive_twist_gauss_identity χ hχ n]
    _ = _ := by ring

/-- TRUE INFINITE q-expansion twist identity. Under mathematical
convergence of both sides (no numerical truncations), exactly computes
ALL twisted coefficients by translating the low-level q-series.
The pure primitive character Gauss-sum normalizing factor is retained.
-/
theorem primitive_twist_infinite_qseries
    {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    (hχ:IsPrimitive χ) (c:ℕ→ℂ) (q:ℂ)
    (hbase:∀ b:ZMod N, Summable (fun n:ℕ => c n * (q * ZMod.stdAddChar b)^n))
    (htwist:Summable (fun n:ℕ => (c n * χ⁻¹ (n:ZMod N)) * q^n)) :
  (∑ b:ZMod N, χ b *
    ∑' n:ℕ, c n * (q * ZMod.stdAddChar b)^n) =
  gaussSum χ ZMod.stdAddChar *
    ∑' n:ℕ, (c n * χ⁻¹ (n:ZMod N)) * q^n := by
  have h0:∀ b:ZMod N, Summable
       (fun n:ℕ => χ b * (c n * (q * ZMod.stdAddChar b)^n)) := by
    intro b
    exact (hbase b).mul_left (χ b)
  calc
    (∑ b:ZMod N, χ b *
      ∑' n:ℕ, c n * (q * ZMod.stdAddChar b)^n) =
    (∑ b:ZMod N, ∑' n:ℕ, χ b * (c n * (q * ZMod.stdAddChar b)^n)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [tsum_mul_left]
    _ = ∑' n:ℕ, (∑ b:ZMod N,
          χ b * (c n * (q * ZMod.stdAddChar b)^n)) := by
      rw [Summable.tsum_finsetSum]
      intro b hb
      exact h0 b
    _ = ∑' n:ℕ, gaussSum χ ZMod.stdAddChar *
             ((c n * χ⁻¹ (n:ZMod N)) * q^n) := by
      apply tsum_congr
      intro n
      exact primitive_twist_single_coefficient χ hχ c q n
    _ = gaussSum χ ZMod.stdAddChar *
       ∑' n:ℕ, (c n * χ⁻¹ (n:ZMod N)) * q^n := by
      rw [tsum_mul_left]

#print axioms primitive_twist_single_coefficient
#print axioms primitive_twist_infinite_qseries
end GPT6HardGZK
