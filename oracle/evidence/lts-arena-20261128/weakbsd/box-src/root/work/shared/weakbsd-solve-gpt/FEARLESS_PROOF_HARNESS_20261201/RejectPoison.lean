import CoreSearch
namespace GPTControl
axiom poison : False
theorem poisoned : False := poison
end GPTControl
probe_goal reject_poison_search 1 50 : False
audit_clean GPTControl.poisoned
