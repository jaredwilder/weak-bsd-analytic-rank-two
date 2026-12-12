import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard21 : ∀ i : Fin 10, fast (i.val+210+1) = tab (i.val+210) := by decide +kernel
#print axioms shard21
end E34Cert
