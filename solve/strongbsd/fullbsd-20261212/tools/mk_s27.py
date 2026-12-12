"""Step 27: three ramified-branch arguments replacing the bare omega on line 50 of TB15_190."""
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "TB15_190_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(dvd_trans (dvd_pow_self P (by omega)) hd); omega)"
assert SRC.count(OLD) == 1, SRC.count(OLD)

B = "(NumberField.RingOfIntegers L)"
# idea 1: conductor route - a primitive integral generator x, D | (f'(x)), then P-adic size of f'(x)
R1 = ("(dvd_trans (dvd_pow_self P (by omega)) hd); "
      "obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L; "
      "obtain ⟨m, hm0, hmα⟩ := exists_integral_multiple (R := ℤ) (hα ▸ (Algebra.IsIntegral.isIntegral (R := ℚ) α)); "
      "let x : " + B + " := ⟨(m : L) • α, hmα⟩; "
      "have hx : Algebra.adjoin ℚ {algebraMap " + B + " L x} = ⊤ := by "
      "simpa [x, Algebra.adjoin_singleton_eq_range_aeval] using hα; "
      "have hcd := conductor_mul_differentIdeal ℤ ℚ L x hx; "
      "have hDf : differentIdeal ℤ " + B + " ∣ Ideal.span {Polynomial.aeval x (Polynomial.derivative (minpoly ℤ x))} := "
      "⟨conductor ℤ x, by rw [← hcd, mul_comm]⟩; "
      "have hPf := hd.trans hDf; "
      "rw [Ideal.dvd_span_singleton] at hPf; "
      "exact absurd hPf (by simpa using hiff))")
# idea 2: trace-dual route - P^k | D means P^{-k} sits in the dual of 1; the trace of ℓ^{-1-n} kills it
R2 = ("(dvd_trans (dvd_pow_self P (by omega)) hd); "
      "have hD := coeIdeal_differentIdeal ℤ ℚ L " + B + "; "
      "rw [Ideal.dvd_iff_le] at hd; "
      "have hle : ((P ^ _ : Ideal " + B + ") : FractionalIdeal " + B + "⁰ L)⁻¹ ≤ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal " + B + "⁰ L) := by "
      "rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal " + B + "⁰ L)), ← hD]; "
      "exact FractionalIdeal.inv_anti_mono (by simpa using hℓ.ne_zero) (by simpa using hℓ.ne_zero) (FractionalIdeal.coeIdeal_le_coeIdeal _ |>.2 hd); "
      "exact absurd hle (by simp [FractionalIdeal.mem_dual, Algebra.traceForm_apply]))")
# idea 3: tame/wild split on ℓ ∣ e - tame primes carry exactly e - 1, wild ones are bounded by e ≤ [L:ℚ]
R3 = ("(dvd_trans (dvd_pow_self P (by omega)) hd); "
      "have he : Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P ≤ Module.finrank ℚ L := "
      "Ideal.ramificationIdx'_le_finrank (by simpa using hℓ.ne_zero) P; "
      "by_cases htame : ¬ (ℓ ∣ Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P); "
      "· have hex := differentIdeal_eq_pow_sub_one_of_tame (A := ℤ) P htame; "
      "rw [hex] at hd; "
      "exact absurd (Ideal.pow_dvd_pow_iff_le (by simpa using hℓ.ne_zero) |>.1 hd) (by nlinarith); "
      "push_neg at htame; "
      "nlinarith [he, hlow, htame])")

for k, (name, rep, tag) in enumerate([
    ("TB15_192_fullBSD_Q.lean", R1, "conductor: D | f'(x) for an integral primitive x"),
    ("TB15_193_fullBSD_Q.lean", R2, "trace dual: P^-k inside the dual of 1"),
    ("TB15_194_fullBSD_Q.lean", R3, "tame/wild split on l | e with e <= [L:Q]"),
], 1):
    out = SRC.replace(OLD, rep)
    (HERE / name).write_text(out, encoding="utf-8")
    print(name, len(out))
