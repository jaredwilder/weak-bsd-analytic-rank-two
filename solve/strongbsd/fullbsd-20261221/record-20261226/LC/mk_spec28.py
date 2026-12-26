"""mk_spec28.py - LC28a/b/c specs (step 22): the rank-0 goal of the p-part theorem, re-aimed.

Base LC27a (rank-0 lattice block proved, 5 kernel errors). Its rank-0 goal inside the p-part theorem is a statement
about real numbers:  Re {S}_f = (q*u) * (2 * period integral),  q = |Sha| * Tamagawa / |torsion|^2.
All three files first PROVE that this goal follows from the identity of two positive rationals  t = q  (t the
L-value ratio the theorem is handed), then take a different arithmetic route to t = q:
  LC28a  every prime: equal valuations of the cross-multiplied naturals      (Nat.eq_iff_prime_padicValNat_eq)
  LC28b  the cleared-denominator identity  t * |torsion|^2 = |Sha| * Tamagawa
  LC28c  two whole-multiple statements  q = m * t  and  t = n * q  (then m * n = 1)
usage: python -u LC/mk_spec28.py
"""
import io
import json
import os

OLD = "hu0.ne'\n      trace_state"

PRE = """hu0.ne'
      have hLCq : (0 : ℚ) < q := hRq ▸ hR
      have hLCt : (0 : ℚ) < t := by
        have h := hd
        rw [ht] at h
        have h' := (mul_pos_iff_of_pos_right hreg).mp h
        exact_mod_cast (mul_pos_iff_of_pos_right hper).mp h'
      suffices hLCkey : t = q by
        have h1' := ht
        rw [hreg1, h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, hLS L hLf, hu] at h1'
        rw [h1', hLCkey]
        push_cast
        ring
"""

BODY = {
    "a": """      have hLCv : ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (t.num.natAbs * q.den) = padicValNat ℓ (q.num.natAbs * t.den) := ?Q2a_rank0_the_L_value_ratio_and_the_arithmetic_number_have_the_same_valuation_at_every_prime
      have hLCn : t.num.natAbs * q.den = q.num.natAbs * t.den :=
        (Nat.eq_iff_prime_padicValNat_eq _ _ (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hLCt.ne')) q.den_nz) (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hLCq.ne')) t.den_nz)).mpr hLCv
      apply Rat.eq_iff_mul_eq_mul.mpr
      have h1n : t.num = (t.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hLCt).le).symm
      have h2n : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hLCq).le).symm
      rw [h1n, h2n]
      exact_mod_cast hLCn""",
    "b": """      have hLCq' := hLCq
      rw [hq] at hLCq' ⊢
      have hLCne : ∀ {a b c : ℚ}, 0 < a * b / c → c ≠ 0 := fun h hz => by rw [hz, div_zero] at h; exact lt_irrefl _ h
      refine (eq_div_iff (hLCne hLCq')).mpr ?Q2a_rank0_the_L_value_ratio_times_torsion_squared_is_sha_times_tamagawa""",
    "c": """      have hLCa : ∃ m : ℕ, q = (m : ℚ) * t := ?Q2a_rank0_the_arithmetic_number_is_a_whole_multiple_of_the_L_value_ratio
      have hLCb : ∃ n : ℕ, t = (n : ℚ) * q := ?Q2a_rank0_the_L_value_ratio_is_a_whole_multiple_of_the_arithmetic_number
      obtain ⟨m, hm⟩ := hLCa
      obtain ⟨n, hn⟩ := hLCb
      have hmn : ((m : ℚ) * n) * q = 1 * q := by rw [one_mul, mul_assoc, ← hn]; exact hm.symm
      have hmn' : m * n = 1 := by exact_mod_cast mul_right_cancel₀ hLCq.ne' hmn
      have hn1 : n = 1 := Nat.dvd_one.mp (Dvd.intro m (by rw [mul_comm]; exact hmn'))
      rw [hn, hn1, Nat.cast_one, one_mul]""",
}

TAG = {
    "a": "LC28a (step 22; fire with: bash LC/lc_fire.sh --priv LC28a_fullBSD_Q.lean): the rank-0 goal of the p-part "
         "theorem is PROVED from an identity of positive rationals t = q, and t = q from equal valuations at EVERY "
         "prime of the cross-multiplied naturals; the goal left there is that valuation identity.",
    "b": "LC28b (step 22; fire with: bash LC/lc_fire.sh --priv LC28b_fullBSD_Q.lean): the rank-0 goal of the p-part "
         "theorem is PROVED from t = q, and t = q from the cleared-denominator identity "
         "t * |torsion|^2 = |Sha| * Tamagawa; that identity is the goal left there.",
    "c": "LC28c (step 22; fire with: bash LC/lc_fire.sh --priv LC28c_fullBSD_Q.lean): the rank-0 goal of the p-part "
         "theorem is PROVED from t = q, and t = q from two whole-multiple statements (q = m * t, t = n * q); those "
         "two are the goals left there.",
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for s in "abc":
        spec = {"tag": TAG[s], "edits": [{"old": OLD, "new": PRE + BODY[s]}]}
        out = os.path.join(here, "spec_LC28%s.json" % s)
        if os.path.exists(out) and "--force" not in os.sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
