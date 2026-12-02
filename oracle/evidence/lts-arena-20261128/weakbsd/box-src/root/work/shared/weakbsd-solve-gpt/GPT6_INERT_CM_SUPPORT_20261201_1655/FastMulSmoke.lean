import E2605FastMul
import Coeff1000Shard_000
/-! True original elliptic E2605 coefficient composite value via exact
prime-factor coprime multiplicativity, not a Gaussian lattice traversal. -/
namespace GPT6CMInert
set_option maxHeartbeats 10000000

theorem fast1D_221_from_13_17 :
    GPT6FastE2605.fastE2605Coeff1D 221 = (-12:ℤ) := by
  have h := fast1D_mul_of_coprime 13 17 (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 221 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 17 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff1000.coeff_17]
  norm_num
#print axioms fast1D_221_from_13_17
end GPT6CMInert
