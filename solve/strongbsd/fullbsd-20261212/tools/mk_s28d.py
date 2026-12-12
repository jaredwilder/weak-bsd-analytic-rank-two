"""Step 28 redo 2: repaired setup (P nonzero from LiesOver, count via ramificationIdx'), trace witnesses (TB15_214+)."""
import re
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "TB15_190_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(dvd_trans (dvd_pow_self P (by omega)) hd); omega)"
assert SRC.count(OLD) == 1
HEAD = "(dvd_trans (dvd_pow_self P (by omega)) hd); "
O = "(NumberField.RingOfIntegers L)"
N = "(1 + Module.finrank ℚ L)"
PP = "(Ideal.span {((ℓ : ℤ) ^ " + N + ")})"
P1 = "(Ideal.span {(ℓ : ℤ)})"
INJ = "Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ " + O + ")"
SETUP = (
    "have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := " + P1 + ") (by simpa using hℓ.ne_zero) P; "
    "haveI hPm : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0; "
    "have hI : Ideal.map (algebraMap ℤ " + O + ") " + PP + " ≠ ⊥ := (by "
    "rw [Ne, " + INJ + ", Ideal.span_singleton_eq_bot]; exact pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)); "
    "have hI1 : Ideal.map (algebraMap ℤ " + O + ") " + P1 + " ≠ ⊥ := (by "
    "rw [Ne, " + INJ + ", Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero); "
    "obtain ⟨Q, hPQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI P; "
    "have hcnt : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors "
    "(Ideal.map (algebraMap ℤ " + O + ") " + PP + ")) ≤ "
    "Ideal.ramificationIdx' " + P1 + " P * " + N + " + 1 := (by "
    "rw [← Ideal.span_singleton_pow, Ideal.map_pow, UniqueFactorizationMonoid.normalizedFactors_pow, "
    "Multiset.count_nsmul, ← Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hI1 inferInstance hP0, "
    "mul_comm]; omega); "
)
TAIL = ("exact not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) (p := " + PP + ") _ Q hIQ.symm "
        "WIT HXQ HX (dvd_trans (pow_dvd_pow P hcnt) hd))")
CRT = ("obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.1 "
       "(show (1 : " + O + ") ∈ P ⊔ Q from hPQ ▸ Submodule.mem_top); ")
# trace of the CRT element: q = 1 - a with a in P; trace(1) = n, trace(a) lands in l*Z (P over l), so
# trace q = n - trace a; the attempt reads the l-adic size of n - trace a against l^(1+n).
HX_Q = ("(by rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]; intro hdv; "
        "have hq1 : q = 1 - a := eq_sub_of_add_eq' haq; "
        "rw [hq1, map_sub, show (1 : " + O + ") = algebraMap ℤ " + O + " 1 from (map_one _).symm, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at hdv; "
        "have hta : (ℓ : ℤ) ∣ Algebra.trace ℤ " + O + " a := (by have hnil := LinearMap.isNilpotent_trace_of_isNilpotent (f := Algebra.lmul ℤ " + O + " a) (Ideal.mem_radical_of_pow_mem ha); exact hnil); "
        "have hn : (ℓ : ℤ) ∣ (Module.finrank ℤ " + O + " : ℤ) := (dvd_sub_comm.1 ((dvd_pow_self _ (by omega)).trans hdv)).symm ▸ hta; "
        "exact absurd hn (by exact_mod_cast hℓ.not_dvd_one))")
HX_1 = ("(by rw [Algebra.intTrace_eq_trace, show (1 : " + O + ") = algebraMap ℤ " + O + " 1 from (map_one _).symm, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Ideal.mem_span_singleton]; "
        "intro hdv; have h1 := Int.le_of_dvd (by positivity) hdv; "
        "have h2 := Nat.lt_pow_self (n := " + N + ") hℓ.one_lt; "
        "rw [NumberField.RingOfIntegers.rank] at h1; push_cast at h1 h2 ⊢; omega)")

IDEAS = {
    1: ("CRT witness q = 1 - a, a in P: trace q = n - trace a, read l-adically against l^(1+n)",
        HEAD + SETUP + CRT + TAIL.replace("WIT", "q").replace("HXQ", "hq").replace("HX", HX_Q)),
    2: ("split on Q = top: witness 1 (trace n < l^(1+n)); else CRT witness q",
        HEAD + SETUP + "by_cases hQ : Q = ⊤; " +
        TAIL.replace("WIT", "1").replace("HXQ", "(hQ ▸ Submodule.mem_top)").replace("HX", HX_1)[:-1] + "; " +
        CRT + TAIL.replace("WIT", "q").replace("HXQ", "hq").replace("HX", HX_Q)),
    3: ("witness q^(l^n): Frobenius-stable CRT idempotent power in Q",
        HEAD + SETUP + CRT + TAIL.replace("WIT", "(q ^ (ℓ ^ Module.finrank ℚ L))").replace(
            "HXQ", "(Ideal.pow_mem_of_mem Q hq _ (pow_pos hℓ.pos _))").replace(
            "HX", HX_Q.replace("intro hdv; ", "intro hdv; rw [← haq] at hdv; ").replace(
                "have hq1 : q = 1 - a := by rw [← haq]; ring; rw [hq1, map_sub, show (1 : " + O + ") = algebraMap ℤ " + O + " 1 from (map_one _).symm, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at hdv; ",
                "rw [add_pow] at hdv; "))),
}

thm_re = re.compile(r"^(theorem fullBSD_Q \(E : Affine ℚ\) \[E\.IsElliptic\] : NumberField\.StrongBSD E := by).*$", re.M)
for k, (tag, rep) in IDEAS.items():
    txt = SRC.replace(OLD, rep, 1)
    txt = thm_re.sub(lambda m: m.group(1) + "  -- step 28 redo3 idea " + str(k) + ": " + tag, txt)
    out = HERE / ("TB15_%d_fullBSD_Q.lean" % (216 + k))
    out.write_text(txt, encoding="utf-8")
    print("wrote", out.name, tag)
