import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard14 : ∀ i : Fin 10, fast (i.val+140+1) = tab (i.val+140) := by decide +kernel
#print axioms shard14
end E34Cert
