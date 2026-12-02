import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_2000 : blockSum 2000 1 = (0:ℤ) := by decide +kernel
#print axioms block_2000
end CrossCloseLattice
