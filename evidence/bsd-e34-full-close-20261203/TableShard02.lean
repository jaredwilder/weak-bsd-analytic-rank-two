import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard02 : ∀ i : Fin 10, fast (i.val+20+1) = tab (i.val+20) := by decide +kernel
#print axioms shard02
end E34Cert
