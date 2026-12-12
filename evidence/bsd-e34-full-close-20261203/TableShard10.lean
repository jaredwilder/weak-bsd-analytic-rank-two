import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard10 : ∀ i : Fin 10, fast (i.val+100+1) = tab (i.val+100) := by decide +kernel
#print axioms shard10
end E34Cert
