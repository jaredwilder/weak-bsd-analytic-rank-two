import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard13 : ∀ i : Fin 10, fast (i.val+130+1) = tab (i.val+130) := by decide +kernel
#print axioms shard13
end E34Cert
