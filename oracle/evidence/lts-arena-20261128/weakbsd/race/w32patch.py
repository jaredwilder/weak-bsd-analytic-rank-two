#!/usr/bin/env python3
"""kbk process r9: patch the 32a1 transplant chunk (w32chunk.lean) with the curve-specific numerics and the
new prime-2 lemmas, then assemble w32.lean = c15r + preamble + chunk. Every replacement must hit (else exit 1)."""
import sys

BASE, PRE, CHUNK, OUT = sys.argv[1:5]
c = open(CHUNK, encoding="utf-8").read()

VALS_OLD_START = "theorem E32_vals_at_two_w"
VALS_NEW = '''theorem E32_vals_at_two_w (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q_w.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-12 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q_w.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) 2
          = exp (-1 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E32Q_Δ_w, E32Q_c₄_w, map_neg, map_ofNat]
  refine ⟨?_, ?_, h2, h3⟩
  · rw [Valuation.map_neg, show (4096 : v.adicCompletion ℚ) = 2 ^ 12 by norm_num, map_pow, h2,
      ← WithZero.exp_nsmul]; norm_num
  · rw [Valuation.map_neg, show (192 : v.adicCompletion ℚ) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3,
      mul_one, ← WithZero.exp_nsmul]; norm_num
'''
i = c.index(VALS_OLD_START)
j = c.index("  exact hv2\n", i) + len("  exact hv2\n")
c = c[:i] + VALS_NEW + c[j:]

REPL = [
    ("theorem E32Q_Δ_w : E32Q_w.Δ = 64", "theorem E32Q_Δ_w : E32Q_w.Δ = -4096"),
    ("theorem E32Q_c₄_w : E32Q_w.c₄ = 48", "theorem E32Q_c₄_w : E32Q_w.c₄ = -192"),
    ("⟨⟨⟨0, 0, 0, -1, 0⟩, by", "⟨⟨⟨0, 0, 0, 4, 0⟩, by"),
    ("not_hasGoodReduction_minimal_w _ _ (E32_vals_at_two_w v hv).1",
     "not_hasGoodReduction_minimal_of_12_6 _ _ (E32_vals_at_two_w v hv).1 (E32_vals_at_two_w v hv).2.1 "
     "(E32_vals_at_two_w v hv).2.2.1 (E32_vals_at_two_w v hv).2.2.2"),
    ("not_hasMultiplicativeReduction_minimal_w _ _ (E32_vals_at_two_w v hv).1 (E32_vals_at_two_w v hv).2",
     "not_hasMultiplicativeReduction_minimal_of_six _ _ (E32_vals_at_two_w v hv).2.1"),
    ("((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal", "((4096 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal"),
    ("((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal", "((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 12 ∈ v.asIdeal"),
    ("v.isPrime.mem_of_pow_mem 6 this", "v.isPrime.mem_of_pow_mem 12 this"),
    ("E32Q_Δ_w, map_ofNat]\n    have := dvr_val_unit v h64\n    simpa using this",
     "E32Q_Δ_w, map_neg, map_ofNat]\n    have := dvr_val_unit v h64\n    simpa [Valuation.map_neg] using this"),
]
for old, new in REPL:
    n = c.count(old)
    if n == 0:
        print("MISSING:", old[:70]); sys.exit(1)
    c = c.replace(old, new)
    print(f"replaced x{n}: {old[:60]}")
with open(OUT, "w", encoding="utf-8") as f:
    f.write(open(BASE, encoding="utf-8").read())
    f.write("\n\n" + open(PRE, encoding="utf-8").read())
    f.write("\n\nopen IsDedekindDomain WithZero IsDiscreteValuationRing\n")
    f.write("variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))\n")
    f.write(c)
print("wrote", OUT)
