import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_600 : blockSum 600 10 = (-1650167615:ℤ) := by decide +kernel
#print axioms block_600
end CrossCloseLattice
