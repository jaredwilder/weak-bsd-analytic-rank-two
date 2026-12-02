import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_400 : blockSum 400 10 = (60100316:ℤ) := by decide +kernel
#print axioms block_400
end CrossCloseLattice
