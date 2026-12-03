import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard19 : ∀ i : Fin 10, fast (i.val+190+1) = tab (i.val+190) := by decide +kernel
#print axioms shard19
end E34Cert
