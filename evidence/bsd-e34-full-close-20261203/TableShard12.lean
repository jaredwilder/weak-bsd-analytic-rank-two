import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard12 : ∀ i : Fin 10, fast (i.val+120+1) = tab (i.val+120) := by decide +kernel
#print axioms shard12
end E34Cert
