#!/usr/bin/env python3
"""kbk process r13: 32a4 (y^2 = x^3 - 11x + 14; B=14) / 32a3 (B=-14) close assembly from the RAW transplanted
chunks of the 32a chain (w32chunk.lean = lines 971-2024, w32c3.lean = 4096-4230, w32c2.lean = 4272-4417).
Usage: w34patch.py BASE PRE CH1 CH3 CH2 TAIL OUT B   (B = 14 or -14)"""
import re, sys

BASE, PRE, CH1, CH3, CH2, TAIL, OUT, B = sys.argv[1:9]
Bs = B  # "14" or "-14"
BPROOF = ("by rw [map_neg, map_ofNat]" if Bs.startswith("-")
          else f"from (map_ofNat (algebraMap R K) {Bs}).symm")
FIX = "<;> first | rfl | norm_num | (push_cast; rfl)"


def must(c, old, new, tag, allow_multi=True):
    n = c.count(old)
    if n == 0:
        print("MISSING", tag, ":", old[:80]); sys.exit(1)
    print(f"{tag}: x{n}")
    return c.replace(old, new)


# ---------------- chunk1: definition, invariants, prime 2 (v(Δ)=9, v(c4)=4), good at odd primes -------------
c1 = open(CH1, encoding="utf-8").read()
c1 = must(c1, "def E32Q_w : WeierstrassCurve ℚ := ⟨0, 0, 0, 4, 0⟩", f"def E32Q_w : WeierstrassCurve ℚ := ⟨0, 0, 0, -11, {Bs}⟩", "c1-def")
c1 = must(c1, "theorem E32Q_Δ_w : E32Q_w.Δ = 64", "theorem E32Q_Δ_w : E32Q_w.Δ = 512", "c1-Δ")
c1 = must(c1, "theorem E32Q_c₄_w : E32Q_w.c₄ = 48", "theorem E32Q_c₄_w : E32Q_w.c₄ = 528", "c1-c4")
# drop the 64/48 helper (replaced below)
i = c1.index("theorem vals_of_two_w"); j = c1.index("section red", i)
c1 = c1[:i] + c1[j:]
c1 = must(c1, "exp (-6 : ℤ)", "exp (-9 : ℤ)", "c1-exp-6")
c1 = must(c1, "exp (6 : ℤ)", "exp (9 : ℤ)", "c1-exp6")
c1 = must(c1, "(a := (6 : ℤ))", "(a := (9 : ℤ))", "c1-a6")
VALS = '''theorem E32_vals_at_two_w (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q_w.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-9 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q_w.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have h33 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 33 = 1 := by
    have := dvr_val_unit v (s := 33) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E32Q_Δ_w, E32Q_c₄_w, map_ofNat]
  constructor
  · rw [show (512 : v.adicCompletion ℚ) = 2 ^ 9 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  · rw [show (528 : v.adicCompletion ℚ) = 2 ^ 4 * 33 by norm_num, map_mul, map_pow, h2, h33, mul_one,
      ← WithZero.exp_nsmul]; norm_num
'''
i = c1.index("theorem E32_vals_at_two_w"); j = c1.index("  exact hv2\n", i) + len("  exact hv2\n")
c1 = c1[:i] + VALS + c1[j:]
c1 = must(c1, "⟨⟨⟨0, 0, 0, -1, 0⟩, by\n    ext <;> simp [E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩",
          f"⟨⟨⟨0, 0, 0, -11, {Bs}⟩, by\n    ext <;> simp [E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat, map_neg] {FIX}⟩⟩",
          "c1-integral")
c1 = must(c1, "((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal", "((512 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal", "c1-h64")
c1 = must(c1, "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal", "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9 ∈ v.asIdeal", "c1-pow")
c1 = must(c1, "v.isPrime.mem_of_pow_mem 6 this", "v.isPrime.mem_of_pow_mem 9 this", "c1-mem")

# ---------------- chunk3: minimal-model counting lemma for a4 = -11, a6 = B -----------------------------------
c3 = open(CH3, encoding="utf-8").read()
c3 = re.sub(r"(?<=\.)(valuation_t_le_one_E32|valuation_r_le_one_E32|exists_integral_variableChange_E32|"
            r"card_reduction_minimal_eq_E32|card_point_reduction_minimal_eq_E32|card_point_minimal_reduction_E32)(?!_w)",
            r"\1_w", c3)
c3 = must(c3, "a₄ = -1)", "a₄ = -11)", "c3-ha4")
c3 = must(c3, "a₆ = 0)", f"a₆ = {Bs})", "c3-ha6")
OLDR = c3[c3.index("  have key : C.r ^ 3 - C.r"):c3.index("  · rw [map_pow]; exact pow_le_one₀ zero_le' ht\n") + len("  · rw [map_pow]; exact pow_le_one₀ zero_le' ht\n")]
NEWR = f'''  have key : C.r ^ 3 + (-11) * C.r = ((C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2) - ({Bs}) := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha4, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + (-11) * C.r + ({Bs}) - C.t ^ 2)) * h6
  apply val_le_one_of_cube_addc v (c := -11)
    (by rw [show (-11 : K) = algebraMap R K (-11) by rw [map_neg, map_ofNat]]; exact valuation_le_one _ _)
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht
  · rw [show ({Bs} : K) = algebraMap R K ({Bs}) {BPROOF}]; exact valuation_le_one _ _
'''
c3 = c3.replace(OLDR, NEWR)
print("c3-rbody: replaced")

# ---------------- chunk2: ap formula + reduction count -------------------------------------------------------
c2 = open(CH2, encoding="utf-8").read()
c2 = re.sub(r"\bE32Q_Δ\b", "E32Q_Δ_w", c2)
c2 = re.sub(r"\bE32Q\b", "E32Q_w", c2)
c2 = re.sub(r"\bE32_good_at_odd\b", "E32_good_at_odd_w", c2)
c2 = must(c2, "⟨0, 0, 0, -1, 0⟩", f"⟨0, 0, 0, -11, {Bs}⟩", "c2-coeffs")
c2 = must(c2, "xy.1 ^ 3 - xy.1", f"xy.1 ^ 3 + (-11) * xy.1 + ({Bs})", "c2-count")
c2 = must(c2, "((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal", "((512 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal", "c2-h64")
c2 = must(c2, "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal", "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9 ∈ w.asIdeal", "c2-pow")
c2 = must(c2, "w.isPrime.mem_of_pow_mem 6 this", "w.isPrime.mem_of_pow_mem 9 this", "c2-mem")
c2 = must(c2, "have h64p : (64 : ZMod p) ≠ 0", "have h64p : (512 : ZMod p) ≠ 0", "c2-h64p")
c2 = must(c2, "have : ((2 ^ 6 : ℕ) : ZMod p) = 0", "have : ((2 ^ 9 : ℕ) : ZMod p) = 0", "c2-h64p2")
c2 = must(c2, "have hEΔ : E.Δ = 64 :=", "have hEΔ : E.Δ = 512 :=", "c2-hEΔ")
c2 = must(c2, "ext <;> simp [W', E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map]",
          "ext <;> simp [W', E32Q_w, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat, map_neg] " + FIX, "c2-hEq")
c2 = must(c2, "ext <;> simp [W', E, WeierstrassCurve.map]", "ext <;> simp [W', E, WeierstrassCurve.map, map_ofNat, map_neg]", "c2-hmapE")
c2 = must(c2, "(by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])",
          "(by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat, map_neg])", "c2-J")
c2 = must(c2, "card_point_minimal_reduction_E32 R W'", "card_point_minimal_reduction_E32_w R W'", "c2-Jname")
c2 = must(c2, "  simp [E, WeierstrassCurve.Affine.equation_iff]\n  constructor <;> intro h <;> linear_combination h",
          "  simp [E, WeierstrassCurve.Affine.equation_iff]\n  try (constructor <;> intro h <;> linear_combination h)", "c2-final")

with open(OUT, "w", encoding="utf-8") as f:
    f.write(open(BASE, encoding="utf-8").read())
    f.write("\n\n" + open(PRE, encoding="utf-8").read())
    f.write("\n\nopen IsDedekindDomain WithZero IsDiscreteValuationRing\n")
    f.write("variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))\n")
    f.write(c1 + "\n" + c3 + "\n" + c2 + "\n" + open(TAIL, encoding="utf-8").read())
print("wrote", OUT)
