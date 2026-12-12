"""Step 28 redo: the trace-witness argument written out inside the full proof (TB15_211+)."""
import re
from pathlib import Path

HERE = Path(__file__).parent
SRC = (HERE / "TB15_190_fullBSD_Q.lean").read_text(encoding="utf-8")
OLD = "(dvd_trans (dvd_pow_self P (by omega)) hd); omega)"
assert SRC.count(OLD) == 1
HEAD = "(dvd_trans (dvd_pow_self P (by omega)) hd); "
O = "(NumberField.RingOfIntegers L)"
PP = "(Ideal.span {((ℓ : ℤ) ^ (1 + Module.finrank ℚ L))})"
SETUP = (
    "haveI hPm : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance "
    "(fun hb => hℓ.ne_zero (by simpa [hb] using hlow)); "
    "have hI : Ideal.map (algebraMap ℤ " + O + ") " + PP + " ≠ ⊥ := (by "
    "rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ " + O + "), "
    "Ideal.span_singleton_eq_bot]; exact pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)); "
    "obtain ⟨Q, hPQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI P; "
    "have hcnt : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors "
    "(Ideal.map (algebraMap ℤ " + O + ") " + PP + ")) ≤ "
    "Ideal.ramificationIdx' (Ideal.span {(ℓ : ℤ)}) P * (1 + Module.finrank ℚ L) + 1 := (by "
    "rw [Ideal.map_span, Set.image_singleton, map_pow, ← Ideal.span_singleton_pow, "
    "UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, "
    "← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count]; nlinarith); "
)
TAIL = ("exact not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) (p := " + PP + ") _ Q hIQ.symm "
        "WIT HXQ HX (dvd_trans (pow_dvd_pow P hcnt) hd))")
CRT = ("obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.1 "
       "(show (1 : " + O + ") ∈ P ⊔ Q from hPQ ▸ Submodule.mem_top); ")
HX_TR = ("(by rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]; "
         "intro hdv; exact hℓ.one_lt.ne' (by simpa using hdv))")

IDEAS = {
    1: ("witness x = 1 with Q = top, trace 1 = n < l^(1+n)",
        HEAD + SETUP + TAIL.replace("WIT", "1").replace(
            "HXQ", "((Ideal.eq_top_iff_one Q).1 (by simpa [hIQ] using hPQ))").replace(
            "HX", "(by rw [Algebra.intTrace_eq_trace, Algebra.trace_eq_finrank_mul_one, Ideal.mem_span_singleton]; "
                  "intro hdv; have := Int.le_of_dvd (by positivity) hdv; "
                  "have := Nat.lt_pow_self (n := 1 + Module.finrank ℚ L) hℓ.one_lt; push_cast at *; omega)")),
    2: ("CRT witness q in Q with q = 1 mod P, trace of q off l^(1+n)",
        HEAD + SETUP + CRT + TAIL.replace("WIT", "q").replace("HXQ", "hq").replace("HX", HX_TR)),
    3: ("CRT witness q^(l^n) (local idempotent power) in Q",
        HEAD + SETUP + CRT + TAIL.replace("WIT", "q ^ (ℓ ^ Module.finrank ℚ L)").replace(
            "HXQ", "(Ideal.pow_mem_of_mem Q hq _ (pow_pos hℓ.pos _))").replace("HX", HX_TR)),
}

thm_re = re.compile(r"^(theorem fullBSD_Q \(E : Affine ℚ\) \[E\.IsElliptic\] : NumberField\.StrongBSD E := by).*$", re.M)
for k, (tag, rep) in IDEAS.items():
    txt = SRC.replace(OLD, rep, 1)
    txt = thm_re.sub(lambda m: m.group(1) + "  -- step 28 redo idea " + str(k) + ": " + tag, txt)
    out = HERE / ("TB15_%d_fullBSD_Q.lean" % (210 + k))
    out.write_text(txt, encoding="utf-8")
    print("wrote", out.name, tag)
