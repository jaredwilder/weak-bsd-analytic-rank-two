import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard01 : ∀ i : Fin 10, fast (i.val+10+1) = tab (i.val+10) := by decide +kernel
#print axioms shard01
end E34Cert
