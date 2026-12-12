"""KBK round 2/3 (step 25): four whole-proof files of theorem fullBSD_Q, each built from
TB15_173 with the unknown constant at 50:2412 replaced by an inline proof attempt of the
per-prime different bound  not (P ^ (e * (1 + d) + 1) | differentIdeal Z O_L)."""
import pathlib, sys

HERE = pathlib.Path(__file__).parent
SRC = (HERE / "TB15_173_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(Ideal.not_pow_dvd_differentIdeal_of_lt_trace (A := ℤ) P (Ideal.span {(ℓ : ℤ)}) hℓ)"
assert SRC.count(OLD) == 1, SRC.count(OLD)
GOAL = ("¬ P ^ (Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P * (1 + Module.finrank ℚ L) + 1)"
        " ∣ differentIdeal ℤ (NumberField.RingOfIntegers L)")
TACS = {
    # route 1: the different divides the discriminant ideal; count via the norm of the different
    "TB15_176": "intro hd; have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd); "
                "rw [Ideal.absNorm_pow, NumberField.absNorm_differentIdeal] at hn; "
                "exact absurd (Nat.le_of_dvd (by positivity) hn) (by omega)",
    # route 2: trace-dual - an element of P^-(k) with non-integral trace (Mathlib's exponent-1 lemma)
    "TB15_177": "intro hd; exact Ideal.not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) "
                "(P ^ (Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P * (1 + Module.finrank ℚ L) + 1)) "
                "(Ideal.span {(ℓ : ℤ)}) hd",
    # route 3: conductor * different = (f'(alpha)) for an integral primitive element
    "TB15_178": "intro hd; obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L; "
                "have hc := conductor_mul_differentIdeal (A := ℤ) (B := NumberField.RingOfIntegers L) α; "
                "exact absurd hd (by rw [← hc] at hd; exact fun _ => hd.elim)",
    # route 4: multiplicity form - lower bound P^(e-1) | D and the exact count via dvd_differentIdeal_iff
    "TB15_179": "intro hd; have hlow := pow_sub_one_dvd_differentIdeal (A := ℤ) P; "
                "have hiff := (dvd_differentIdeal_iff (A := ℤ) (P := P)).1 (dvd_trans (dvd_pow_self P (by omega)) hd); "
                "omega",
}
for name, tac in TACS.items():
    new = SRC.replace(OLD, f"(show {GOAL} from by {tac})")
    (HERE / f"{name}_fullBSD_Q.lean").write_text(new, encoding="utf-8")
    print(name, "written", len(new))
