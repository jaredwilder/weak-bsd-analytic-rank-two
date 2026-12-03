import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard25 : ∀ i : Fin 10, fast (i.val+250+1) = tab (i.val+250) := by decide +kernel
#print axioms shard25
end E34Cert
