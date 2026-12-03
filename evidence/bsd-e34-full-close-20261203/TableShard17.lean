import TableData
namespace E34Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem shard17 : ∀ i : Fin 10, fast (i.val+170+1) = tab (i.val+170) := by decide +kernel
#print axioms shard17
end E34Cert
