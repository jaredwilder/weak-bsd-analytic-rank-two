import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard16 : ∀ i : Fin 10, fast (i.val+160+1) = tab (i.val+160) := by decide +kernel
#print axioms shard16
end E34Cert
