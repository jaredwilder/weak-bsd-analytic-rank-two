import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard20 : ∀ i : Fin 10, fast (i.val+200+1) = tab (i.val+200) := by decide +kernel
#print axioms shard20
end E34Cert
