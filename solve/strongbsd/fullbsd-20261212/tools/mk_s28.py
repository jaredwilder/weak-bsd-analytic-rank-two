"""Step 28 (thinkbigger): one full-proof file per big route, built from TB15_190."""
import re
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "TB15_190_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(dvd_trans (dvd_pow_self P (by omega)) hd); omega)"
assert SRC.count(OLD) == 1, SRC.count(OLD)
HEAD = "(dvd_trans (dvd_pow_self P (by omega)) hd); "
N = "Module.finrank ℚ L"
E = "Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P"

IDEAS = {
    1: ("Serre bound via intTrace_not_mem at p = span{l^(1+n)}",
        [(OLD, HEAD + "exact not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) "
          "(p := Ideal.span {((ℓ : ℤ) ^ (1 + " + N + "))}) (P ^ (" + E + " * (1 + " + N + ") + 1)) "
          "_ ?_ _ ?_ ?_ hd)")]),
    2: ("e <= n plus l^n > n closes the valuation count",
        [(OLD, HEAD + "have hen : " + E + " ≤ " + N + " := Ideal.ramificationIdx_le_finrank "
          "(R := ℤ) (S := (NumberField.RingOfIntegers L)) (K := ℚ) (L := L) P; "
          "have hlt := Nat.lt_pow_self (n := " + N + ") (show 1 < ℓ by omega); omega)")]),
    3: ("hiff contradicts not_dvd_differentIdeal_iff (unramified side)",
        [(OLD, HEAD + "exact absurd (dvd_trans (dvd_pow_self P (by omega)) hd) "
          "((not_dvd_differentIdeal_iff (A := ℤ) (P := P)).2 ?_))")]),
    4: ("absNorm comparison of P^(e(1+n)+1) against the different",
        [(OLD, HEAD + "have hN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd); omega)")]),
    5: ("sha uniform exponent from finite card annihilates",
        [("?sha_uniform_exponent", "⟨Nat.card _, Nat.card_pos, fun c _ => card_nsmul_eq_zero⟩")]),
    6: ("local root from global root via minpoly divisibility and inertia",
        [("?local_decomposition_root", "(by simpa using minpoly.aeval (vℓ.adicCompletion ℚ) (ιM α))")]),
}

thm_re = re.compile(r"^(theorem fullBSD_Q \(E : Affine ℚ\) \[E\.IsElliptic\] : NumberField\.StrongBSD E := by).*$", re.M)
assert len(thm_re.findall(SRC)) == 1
for k, (tag, subs) in IDEAS.items():
    txt = SRC
    for old, new in subs:
        assert txt.count(old) >= 1, (k, old)
        txt = txt.replace(old, new, 1)
    txt = thm_re.sub(lambda m: m.group(1) + "  -- step 28 idea " + str(k) + ": " + tag, txt)
    out = HERE / ("TB15_%d_fullBSD_Q.lean" % (204 + k))
    out.write_text(txt, encoding="utf-8")
    print("wrote", out.name, tag)
