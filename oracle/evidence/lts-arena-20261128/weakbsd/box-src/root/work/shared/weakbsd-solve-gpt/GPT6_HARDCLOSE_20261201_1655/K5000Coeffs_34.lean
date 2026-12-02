import Coeff5000Shard_032
import Coeff5000Shard_033
/-! K5000 kernel assembly group 34: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_34 : List ℕ := [4257,4261,4269,4273,4277,4281,4289,4293,4297,4301,4309,4313,4317,4321,4329,4333,4337,4341,4349,4353,4357,4361,4369,4373,4377]
def k5GroupPairs_34 : List (ℕ × ℤ) := [(4257,0),(4261,130),(4269,0),(4273,-114),(4277,0),(4281,0),(4289,130),(4293,-126),(4297,-122),(4301,0),(4309,0),(4313,0),(4317,0),(4321,140),(4329,36),(4333,0),(4337,-98),(4341,0),(4349,-86),(4353,0),(4357,2),(4361,70),(4369,4),(4373,46),(4377,0)]

theorem k5GroupActual_34 :
  k5GroupIndex_34.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_34 := by
  simp only [k5GroupIndex_34, k5GroupPairs_34,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4257,
    GPT6Coeff5000.coeff_4261,
    GPT6Coeff5000.coeff_4269,
    GPT6Coeff5000.coeff_4273,
    GPT6Coeff5000.coeff_4277,
    GPT6Coeff5000.coeff_4281,
    GPT6Coeff5000.coeff_4289,
    GPT6Coeff5000.coeff_4293,
    GPT6Coeff5000.coeff_4297,
    GPT6Coeff5000.coeff_4301,
    GPT6Coeff5000.coeff_4309,
    GPT6Coeff5000.coeff_4313,
    GPT6Coeff5000.coeff_4317,
    GPT6Coeff5000.coeff_4321,
    GPT6Coeff5000.coeff_4329,
    GPT6Coeff5000.coeff_4333,
    GPT6Coeff5000.coeff_4337,
    GPT6Coeff5000.coeff_4341,
    GPT6Coeff5000.coeff_4349,
    GPT6Coeff5000.coeff_4353,
    GPT6Coeff5000.coeff_4357,
    GPT6Coeff5000.coeff_4361,
    GPT6Coeff5000.coeff_4369,
    GPT6Coeff5000.coeff_4373,
    GPT6Coeff5000.coeff_4377]

#print axioms k5GroupActual_34
end GPT6HardClose
