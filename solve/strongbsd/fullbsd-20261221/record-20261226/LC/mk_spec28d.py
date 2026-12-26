"""mk_spec28d.py - LC28d spec (step 22, next shot): in LC28a's rank-0 route every prime that divides neither the
L-value ratio t nor the arithmetic number q is DISCHARGED (both valuations are 0); the goal left there speaks only of
the finitely many primes dividing t.num * t.den * q.num * q.den.     usage: python -u LC/mk_spec28d.py
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec28 as m  # noqa: E402

HOLE_LINE = m.BODY["a"].split("\n", 1)[0]
REST = m.BODY["a"].split("\n", 1)[1]
NEW_HEAD = """      have hLCfin : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t.num.natAbs * t.den * q.num.natAbs * q.den → padicValNat ℓ (t.num.natAbs * q.den) = padicValNat ℓ (q.num.natAbs * t.den) := ?Q2a_rank0_same_valuation_at_each_prime_dividing_the_L_value_ratio_or_the_arithmetic_number
      have hLCv : ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (t.num.natAbs * q.den) = padicValNat ℓ (q.num.natAbs * t.den) := by
        intro ℓ hℓ
        by_cases hdv : ℓ ∣ t.num.natAbs * t.den * q.num.natAbs * q.den
        · exact hLCfin ℓ hℓ hdv
        · have hA : ¬ ℓ ∣ t.num.natAbs * q.den := fun h => hdv (by
            rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
            · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _) _
            · exact Dvd.dvd.mul_left h1 _)
          have hB : ¬ ℓ ∣ q.num.natAbs * t.den := fun h => hdv (by
            rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
            · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 _) _
            · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 _) _) _)
          rw [padicValNat.eq_zero_of_not_dvd hA, padicValNat.eq_zero_of_not_dvd hB]
"""
TAG = ("LC28d (step 22, next shot; fire with: bash LC/lc_fire.sh --priv LC28d_fullBSD_Q.lean): rank 0, every prime "
       "dividing neither the L-value ratio nor the arithmetic number is DISCHARGED (both valuations 0); the goal left "
       "there speaks only of the finitely many primes dividing t.num * t.den * q.num * q.den.")


def main() -> int:
    if not HOLE_LINE.strip().startswith("have hLCv"):
        raise SystemExit("REFUSED: LC28a body no longer opens with the hLCv line")
    spec = {"tag": TAG, "edits": [{"old": m.OLD, "new": m.PRE + NEW_HEAD + REST}]}
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "spec_LC28d.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
