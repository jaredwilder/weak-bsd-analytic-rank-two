import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard05 : ∀ i : Fin 10, fast (i.val+50+1) = tab (i.val+50) := by decide +kernel
#print axioms shard05
end E34Cert
