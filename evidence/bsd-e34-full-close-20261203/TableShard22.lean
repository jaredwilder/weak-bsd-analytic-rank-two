import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard22 : ∀ i : Fin 10, fast (i.val+220+1) = tab (i.val+220) := by decide +kernel
#print axioms shard22
end E34Cert
