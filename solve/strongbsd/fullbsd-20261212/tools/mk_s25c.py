"""Round 3/3 of KBK step 25: replace the nonexistent count lemma with real Mathlib routes.

Reads TB15_177/178/179, writes TB15_180..183 (whole-proof files, statement untouched).
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).parent
OLD = "UniqueFactorizationMonoid.pow_count_normalizedFactors_dvd P (differentIdeal ℤ (NumberField.RingOfIntegers L))"
D = "(differentIdeal ℤ (NumberField.RingOfIntegers L))"
NE0 = ("(by first | exact differentIdeal_ne_bot | exact (differentIdeal_ne_bot (A := ℤ)) "
       "| simp | exact fun h => by simp_all)")

ROUTE_PROD = ("(show P ^ _ ∣ " + D + " from by rw [← Multiset.prod_replicate]; "
              "exact (Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mpr le_rfl)).trans "
              "(UniqueFactorizationMonoid.prod_normalizedFactors " + NE0 + ").dvd)")

ROUTE_EMULT = ("(show P ^ _ ∣ " + D + " from by apply pow_dvd_of_le_emultiplicity; "
               "rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors "
               "(by first | exact (Ideal.prime_of_isPrime (by assumption) (by assumption)).irreducible "
               "| exact Prime.irreducible (by assumption) | exact Irreducible.of_prime (by assumption)) " + NE0 + ", normalize_eq])")

JOBS = [
    ("TB15_179_fullBSD_Q.lean", "TB15_180_fullBSD_Q.lean", ROUTE_PROD, []),
    ("TB15_179_fullBSD_Q.lean", "TB15_181_fullBSD_Q.lean", ROUTE_EMULT, []),
    ("TB15_177_fullBSD_Q.lean", "TB15_182_fullBSD_Q.lean", ROUTE_PROD,
     [("Ideal.not_dvd_differentIdeal_of_intTrace_not_mem", "not_dvd_differentIdeal_of_intTrace_not_mem")]),
    ("TB15_178_fullBSD_Q.lean", "TB15_183_fullBSD_Q.lean", ROUTE_PROD, []),
]

def main() -> int:
    for src, dst, route, extra in JOBS:
        text = (HERE / src).read_text(encoding="utf-8")
        if OLD not in text:
            print(f"MISS {src}: count call not found")
            return 1
        out = text.replace(OLD, route)
        for a, b in extra:
            out = out.replace(a, b)
        (HERE / dst).write_text(out, encoding="utf-8")
        print(f"WROTE {dst} ({len(out)} chars)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
