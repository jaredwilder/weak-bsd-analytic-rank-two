import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_200 : blockSum 200 10 = (-9120355:ℤ) := by decide +kernel
#print axioms block_200
end CrossCloseLattice
