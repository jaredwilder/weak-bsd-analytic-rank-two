import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard28 : ∀ i : Fin 10, fast (i.val+280+1) = tab (i.val+280) := by decide +kernel
#print axioms shard28
end E34Cert
