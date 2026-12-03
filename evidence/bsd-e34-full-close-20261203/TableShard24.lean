import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard24 : ∀ i : Fin 10, fast (i.val+240+1) = tab (i.val+240) := by decide +kernel
#print axioms shard24
end E34Cert
