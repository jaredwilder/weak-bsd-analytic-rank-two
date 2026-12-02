import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_300 : blockSum 300 10 = (-3358169:ℤ) := by decide +kernel
#print axioms block_300
end CrossCloseLattice
