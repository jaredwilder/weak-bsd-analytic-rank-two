import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_1600 : blockSum 1600 10 = (-25584950:ℤ) := by decide +kernel
#print axioms block_1600
end CrossCloseLattice
