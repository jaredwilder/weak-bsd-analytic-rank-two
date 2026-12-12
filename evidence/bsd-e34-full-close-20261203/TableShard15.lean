import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard15 : ∀ i : Fin 10, fast (i.val+150+1) = tab (i.val+150) := by decide +kernel
#print axioms shard15
end E34Cert
