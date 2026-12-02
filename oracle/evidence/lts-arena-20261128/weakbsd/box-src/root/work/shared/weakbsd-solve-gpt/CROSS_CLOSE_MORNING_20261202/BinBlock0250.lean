import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_250 : blockSum 250 10 = (-8243207:ℤ) := by decide +kernel
#print axioms block_250
end CrossCloseLattice
