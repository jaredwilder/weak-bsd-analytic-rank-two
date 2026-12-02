import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_100 : blockSum 100 10 = (116965:ℤ) := by decide +kernel
#print axioms block_100
end CrossCloseLattice
