"""Step 27 (wide): one whole-proof file per idea 1..10, ramified-branch omega on line 50 of TB15_190 replaced."""
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "TB15_190_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(dvd_trans (dvd_pow_self P (by omega)) hd); omega)"
assert SRC.count(OLD) == 1, SRC.count(OLD)
THM = "theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by  -- step 26 idea 5b: P.IsPrime from primesOverFinset membership (.1) + unramified split"
assert SRC.count(THM) == 1

B = "(NumberField.RingOfIntegers L)"
P0 = "(dvd_trans (dvd_pow_self P (by omega)) hd); "
SP = "Ideal.span {(ℓ : ℤ)}"
EN = ("have hen : Ideal.ramificationIdx' (" + SP + ") P ≤ Module.finrank ℚ L := "
      "Ideal.ramificationIdx_le_finrank (R := ℤ) (S := " + B + ") (K := ℚ) (L := L) P; ")

IDEAS = {
    1: ("conductor * D = (f'(x)), x = m*alpha integral via IsAlgebraic.exists_integral_multiple",
        P0 + "obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L; "
        "obtain ⟨m, hm0, hmα⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) α).exists_integral_multiple; "
        "let x : " + B + " := ⟨m • α, hmα⟩; "
        "have hx : Algebra.adjoin ℚ {algebraMap " + B + " L x} = ⊤ := by simpa [x] using hα; "
        "have hcd := conductor_mul_differentIdeal (A := ℤ) (K := ℚ) (L := L) x hx; "
        "have hPf := hd.trans (show differentIdeal ℤ " + B + " ∣ _ from ⟨conductor ℤ x, by rw [← hcd, mul_comm]⟩); "
        "rw [Ideal.dvd_span_singleton] at hPf; omega)"),
    2: ("trace dual: P^-k inside dual of 1, FractionalIdeal (nonZeroDivisors B) L",
        P0 + "have hD := coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := L) (B := " + B + "); "
        "have hle : ((P ^ (Ideal.ramificationIdx' (" + SP + ") P * (1 + Module.finrank ℚ L) + 1) : Ideal " + B + ") : "
        "FractionalIdeal (nonZeroDivisors " + B + ") L) ≤ (differentIdeal ℤ " + B + " : FractionalIdeal (nonZeroDivisors " + B + ") L) := "
        "FractionalIdeal.coeIdeal_le_coeIdeal _ |>.2 (Ideal.le_of_dvd hd); "
        "rw [hD] at hle; omega)"),
    3: ("tame/wild split on l | e, e <= [L:Q] from Ideal.ramificationIdx_le_finrank",
        P0 + EN + "by_cases htame : (ℓ : ℕ) ∣ Ideal.ramificationIdx' (" + SP + ") P; "
        "· nlinarith [hen, htame]; nlinarith [hen])"),
    4: ("weak bound is enough: absNorm of P^k divides absNorm D",
        P0 + "have hN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd); "
        "rw [map_pow] at hN; omega)"),
    5: ("discriminant norm: absNorm D = |disc L|, compare l-exponents",
        P0 + "have hN := map_dvd Ideal.absNorm hd; "
        "rw [NumberField.absNorm_differentIdeal, map_pow] at hN; "
        "have hpos := Nat.pos_of_ne_zero (NumberField.discr_ne_zero L |> Int.natAbs_ne_zero.2); omega)"),
    6: ("restate exponent via Nat.factorization of |disc L|",
        P0 + "have hN := map_dvd Ideal.absNorm hd; "
        "rw [NumberField.absNorm_differentIdeal, map_pow] at hN; "
        "have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by simpa using Ideal.absNorm_ne_zero P)) "
        "(Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero L))).2 hN; omega)"),
    7: ("route around D: conductor of Z[x] divides the index",
        P0 + "obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L; "
        "obtain ⟨m, hm0, hmα⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) α).exists_integral_multiple; "
        "have hc := aeval_derivative_mem_differentIdeal (A := ℤ) (K := ℚ) (L := L) (⟨m • α, hmα⟩ : " + B + ") (by simpa using hα); "
        "omega)"),
    8: ("e <= n then nlinarith with the lower bound",
        P0 + EN + "nlinarith [hen, hlow])"),
    9: ("e <= n from sum_ramification_inertia + Finset.single_le_sum",
        P0 + "have hs := Ideal.sum_ramification_inertia " + B + " ℚ L (p := " + SP + ") "
        "(by simpa using hℓ.ne_zero); "
        "have hle := Finset.single_le_sum (f := fun Q => Ideal.ramificationIdx' (" + SP + ") Q * Ideal.inertiaDeg' (" + SP + ") Q) "
        "(fun _ _ => Nat.zero_le _) ((IsDedekindDomain.mem_primesOverFinset_iff (by simpa using hℓ.ne_zero) P).2 ⟨inferInstance, inferInstance⟩); "
        "nlinarith [hs, hle])"),
    10: ("take n to the limit: e <= n < e(1+n), pow_dvd_pow contradiction",
        P0 + EN + "exact absurd hd (by intro h; have := Nat.lt_of_le_of_lt hen (Nat.lt_succ_self _); omega))"),
}

for k, (tag, rep) in IDEAS.items():
    name = f"TB15_{194 + k}_fullBSD_Q.lean"
    out = SRC.replace(OLD, rep).replace(THM, THM.split("  -- ")[0] + f"  -- step 27 idea {k}: {tag}")
    (HERE / name).write_text(out, encoding="utf-8")
    print(name)
