import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_500 : blockSum 500 10 = (695966733:ℤ) := by decide +kernel
#print axioms block_500
end CrossCloseLattice
