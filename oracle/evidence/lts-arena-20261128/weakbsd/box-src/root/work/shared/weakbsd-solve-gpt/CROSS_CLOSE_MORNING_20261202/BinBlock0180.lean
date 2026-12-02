import BinnedRows
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block_180 : blockSum 180 10 = (-1334252:ℤ) := by decide +kernel
#print axioms block_180
end CrossCloseLattice
