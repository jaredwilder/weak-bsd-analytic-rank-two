import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_160 : blockSum 160 10 = (-1902606:ℤ) := by decide +kernel
#print axioms block_160
end CrossCloseLattice
