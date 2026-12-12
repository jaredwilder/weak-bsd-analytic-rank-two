import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard27 : ∀ i : Fin 10, fast (i.val+270+1) = tab (i.val+270) := by decide +kernel
#print axioms shard27
end E34Cert
