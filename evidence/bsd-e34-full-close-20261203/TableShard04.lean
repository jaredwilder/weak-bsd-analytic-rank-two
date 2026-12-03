import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard04 : ∀ i : Fin 10, fast (i.val+40+1) = tab (i.val+40) := by decide +kernel
#print axioms shard04
end E34Cert
