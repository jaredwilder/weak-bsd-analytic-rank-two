"""Port descent41/E41Descent.lean (CLEAN, p = 41) to a prime p = 1 mod 8 with the same mod-16 cut.
Usage (cwd = gapiso): python rankfam/port_descent.py p rankfam/E{p}Descent.lean
Changes vs the template: literal 41/82/164/1681/3362 -> p/2p/4p/p^2/2p^2 (word-bounded),
names E41/R2D41 -> E{p}/R2D{p}, not_sq bound -> isqrt(p), and the `decide` on Nat.divisors(2p^2)
replaced by a size-free proof (Nat.dvd_prime / Nat.dvd_prime_pow)."""
import re
import sys
from math import isqrt

p = int(sys.argv[1]); out = sys.argv[2]
src = open("descent41/E41Descent.lean", encoding="utf-8").read()
assert src.count("z ≤ 6") == 1 and src.count("-6 ≤ z") == 1

d0 = src.index("set_option maxRecDepth 100000 in\ntheorem divs2312")
d1 = src.index("def D8")
src = src[:d0] + src[d1:]
i0 = src.index("theorem nat_red")
i1 = src.index("theorem gred")
new_nat_red = f"""theorem nat_red (n : ℕ) (hn : n ∣ 3362) : ∃ d t : ℤ, d ∈ D8 ∧ (n : ℤ) = d * t ^ 2 := by
  have hn' : n ∣ 2 * 41 ^ 2 := by norm_num; exact hn
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hn'
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 41)).1 hv
  rcases (Nat.dvd_prime Nat.prime_two).1 hu with rfl | rfl <;> interval_cases k
  · exact ⟨1, 1, by simp [D8], by norm_num⟩
  · exact ⟨41, 1, by simp [D8], by norm_num⟩
  · exact ⟨1, 41, by simp [D8], by norm_num⟩
  · exact ⟨2, 1, by simp [D8], by norm_num⟩
  · exact ⟨82, 1, by simp [D8], by norm_num⟩
  · exact ⟨2, 41, by simp [D8], by norm_num⟩

"""
src = src[:i0] + new_nat_red + src[i1:]
k = isqrt(p)
src = src.replace("z ≤ 6", f"z ≤ {k}").replace("-6 ≤ z", f"-{k} ≤ z")
# identifiers first (word-bounded literals below never touch them)
src = src.replace("R2D41", f"R2D{p}").replace("E41", f"E{p}")
src = src.replace("y² = x³ − 34²x", f"y² = x³ − {p}²x")
for old, new in ((3362, 2 * p * p), (1681, p * p), (164, 4 * p), (82, 2 * p), (41, p)):
    src = re.sub(rf"(?<![\w.]){old}(?![\w.])", str(new), src)
open(out, "w", encoding="utf-8").write(src)
print("wrote", out, "isqrt", k)
