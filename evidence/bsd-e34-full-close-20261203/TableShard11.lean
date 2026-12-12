import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard11 : ∀ i : Fin 10, fast (i.val+110+1) = tab (i.val+110) := by decide +kernel
#print axioms shard11
end E34Cert
