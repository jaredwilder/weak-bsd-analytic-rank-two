import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard23 : ∀ i : Fin 10, fast (i.val+230+1) = tab (i.val+230) := by decide +kernel
#print axioms shard23
end E34Cert
