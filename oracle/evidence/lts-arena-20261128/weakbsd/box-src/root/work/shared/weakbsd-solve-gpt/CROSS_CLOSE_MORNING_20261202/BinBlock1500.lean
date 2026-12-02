import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_1500 : blockSum 1500 10 = (-215506239:ℤ) := by decide +kernel
#print axioms block_1500
end CrossCloseLattice
