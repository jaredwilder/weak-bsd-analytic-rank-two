import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard18 : ∀ i : Fin 10, fast (i.val+180+1) = tab (i.val+180) := by decide +kernel
#print axioms shard18
end E34Cert
