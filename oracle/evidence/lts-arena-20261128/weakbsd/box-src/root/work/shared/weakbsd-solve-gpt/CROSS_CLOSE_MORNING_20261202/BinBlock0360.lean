import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_360 : blockSum 360 10 = (13679566:ℤ) := by decide +kernel
#print axioms block_360
end CrossCloseLattice
