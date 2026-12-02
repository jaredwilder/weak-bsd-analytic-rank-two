import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_50 : blockSum 50 10 = (-15506:ℤ) := by decide +kernel
#print axioms block_50
end CrossCloseLattice
