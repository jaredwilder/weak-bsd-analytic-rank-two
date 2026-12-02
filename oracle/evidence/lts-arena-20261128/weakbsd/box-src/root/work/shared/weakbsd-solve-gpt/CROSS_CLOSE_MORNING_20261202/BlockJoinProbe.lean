import BinBlock0000
import BinBlock0010
namespace CrossCloseLattice
theorem test_join : blockSum 0 20 = (-23276:ℤ) := by
  change blockSum 0 (10+10) = _
  rw [blockSplit,block_0]
  rw [show (0+10:ℕ)=10 by decide,block_10]
  norm_num
end CrossCloseLattice
