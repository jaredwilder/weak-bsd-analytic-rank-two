import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard26 : ∀ i : Fin 10, fast (i.val+260+1) = tab (i.val+260) := by decide +kernel
#print axioms shard26
end E34Cert
