import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard29 : ∀ i : Fin 10, fast (i.val+290+1) = tab (i.val+290) := by decide +kernel
#print axioms shard29
end E34Cert
