import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_1000 : blockSum 1000 10 = (1220346770511:ℤ) := by decide +kernel
#print axioms block_1000
end CrossCloseLattice
