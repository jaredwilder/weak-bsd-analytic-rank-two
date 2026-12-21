import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard06 : ∀ i : Fin 10, fast (i.val+60+1) = tab (i.val+60) := by decide +kernel
#print axioms shard06
end E34Cert
