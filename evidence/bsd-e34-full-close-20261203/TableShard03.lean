import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard03 : ∀ i : Fin 10, fast (i.val+30+1) = tab (i.val+30) := by decide +kernel
#print axioms shard03
end E34Cert
