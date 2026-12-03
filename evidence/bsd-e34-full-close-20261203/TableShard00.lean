import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard00 : ∀ i : Fin 10, fast (i.val+0+1) = tab (i.val+0) := by decide +kernel
#print axioms shard00
end E34Cert
