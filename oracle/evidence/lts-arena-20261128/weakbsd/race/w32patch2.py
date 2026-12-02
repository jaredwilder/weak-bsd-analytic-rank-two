#!/usr/bin/env python3
"""kbk process r9: full 32a1 close assembly.
w32full.lean = c15r + preamble(prime-2 lemmas, count bridge, rank 0) + chunk1(prime-2/recursion, patched)
              + chunk2(odd-prime ap formula + reduction count, patched) + close tail."""
import re, sys

BASE, PRE, CH1, CH2, TAIL, OUT, CH3 = sys.argv[1:8]
FIX_EXT = "<;> first | rfl | norm_num | (push_cast; rfl)"


def must(c, old, new, tag):
    n = c.count(old)
    if n == 0:
        print("MISSING", tag, ":", old[:70]); sys.exit(1)
    print(f"{tag}: x{n}")
    return c.replace(old, new)


c1 = open(CH1, encoding="utf-8").read()
c1 = must(c1, "ext <;> simp [E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩",
          "ext <;> simp [E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat] " + FIX_EXT + "⟩⟩",
          "c1-integral")

# chunk3: the minimal-model reduction-count chain, a4 = -1 -> a4 = 4
c3 = open(CH3, encoding="utf-8").read()
c3 = re.sub(r"(?<=\.)(valuation_t_le_one_E32|valuation_r_le_one_E32|exists_integral_variableChange_E32|"
            r"card_reduction_minimal_eq_E32|card_point_reduction_minimal_eq_E32|card_point_minimal_reduction_E32)(?!_w)",
            r"\1_w", c3)
c3 = must(c3, "a₄ = -1)", "a₄ = 4)", "c3-ha4")
c3 = must(c3, "have key : C.r ^ 3 - C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by",
          "have key : C.r ^ 3 + 4 * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by", "c3-key")
c3 = must(c3, "linear_combination (-(C.r ^ 3 - C.r - C.t ^ 2)) * h6",
          "linear_combination (-(C.r ^ 3 + 4 * C.r - C.t ^ 2)) * h6", "c3-lc")
c3 = must(c3, "apply val_le_one_of_cube_sub'_w v",
          "apply val_le_one_of_cube_add4 v (by rw [show (4 : K) = algebraMap R K 4 from (map_ofNat (algebraMap R K) 4).symm]; exact valuation_le_one _ _)",
          "c3-cube")

c2 = open(CH2, encoding="utf-8").read()
c2 = re.sub(r"\bE32Q_Δ\b", "E32Q_Δ_w", c2)
c2 = re.sub(r"\bE32Q\b", "E32Q_w", c2)
c2 = re.sub(r"\bE32_good_at_odd\b", "E32_good_at_odd_w", c2)
c2 = must(c2, "⟨0, 0, 0, -1, 0⟩", "⟨0, 0, 0, 4, 0⟩", "c2-coeffs")
c2 = must(c2, "xy.1 ^ 3 - xy.1", "xy.1 ^ 3 + 4 * xy.1", "c2-count")
c2 = must(c2, "((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal", "((4096 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal", "c2-h64")
c2 = must(c2, "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal", "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 12 ∈ w.asIdeal", "c2-pow")
c2 = must(c2, "w.isPrime.mem_of_pow_mem 6 this", "w.isPrime.mem_of_pow_mem 12 this", "c2-mem")
c2 = must(c2, """  have h64p : (64 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))""",
"""  have h64p : (-4096 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 12 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))""", "c2-h64p")
c2 = must(c2, "have hEΔ : E.Δ = 64 :=", "have hEΔ : E.Δ = -4096 :=", "c2-hEΔ")
c2 = must(c2, "E32Q_Δ_w, map_ofNat]\n    simpa using dvr_val_unit w h64",
          "E32Q_Δ_w, map_neg, map_ofNat]\n    simpa [Valuation.map_neg] using dvr_val_unit w h64", "c2-hW")
c2 = must(c2, "ext <;> simp [W', E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map]",
          "ext <;> simp [W', E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat] " + FIX_EXT, "c2-hEq")
c2 = must(c2, "ext <;> simp [W', E, WeierstrassCurve.map]", "ext <;> simp [W', E, WeierstrassCurve.map, map_ofNat]", "c2-hmapE")
c2 = must(c2, "(by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])",
          "(by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat])", "c2-J")
c2 = must(c2, "card_point_minimal_reduction_E32 R W'", "card_point_minimal_reduction_E32_w R W'", "c2-Jname")
c2 = must(c2, "  simp [E, WeierstrassCurve.Affine.equation_iff]\n  constructor <;> intro h <;> linear_combination h",
          "  simp [E, WeierstrassCurve.Affine.equation_iff]\n  try (constructor <;> intro h <;> linear_combination h)",
          "c2-final")

with open(OUT, "w", encoding="utf-8") as f:
    f.write(open(BASE, encoding="utf-8").read())
    f.write("\n\n" + open(PRE, encoding="utf-8").read())
    f.write(c1)
    f.write("\n" + c3)
    f.write("\n" + c2)
    f.write("\n" + open(TAIL, encoding="utf-8").read())
print("wrote", OUT)
