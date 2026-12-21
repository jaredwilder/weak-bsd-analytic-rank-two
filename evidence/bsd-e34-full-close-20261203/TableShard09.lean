import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard09 : ∀ i : Fin 10, fast (i.val+90+1) = tab (i.val+90) := by decide +kernel
#print axioms shard09
end E34Cert
