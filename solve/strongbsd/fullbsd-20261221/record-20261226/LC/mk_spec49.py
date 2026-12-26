"""mk_spec49.py - LC49a spec (cowboy ride, volleys 5-6).

Base LC48c. Adds:
  LC_regulator_scaling_mul_int               positive control of the regulator theorem: for multiplication by m != 0
                                             (heights scale by m^2) the theorem returns n with n^2 = (m^2)^rank
  LC_odd_rank_of_root_number_neg             root number -1  =>  the rank is odd
  LC_infinite_order_point_of_root_number_neg root number -1  =>  a rational point of infinite order exists
  LC_even_rank_of_root_number_one            root number +1  =>  the rank is even
usage: python -u LC/mk_spec49.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
AH = "/-- Rank one: every non-torsion point has ⟨z, z⟩ = n² · Reg with n = [E(ℚ)/tors : ℤ z] > 0. -/"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
RK = "Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)"
BIND = (
    "(E : Affine ℚ) [E.IsElliptic] (L Λ : ℂ → ℂ)\n"
    "    (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (N : ℕ) (hN : 0 < N)\n"
    "    (hΛL : ∀ s : ℂ, 0 < s.re →\n"
    "      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)\n"
    "    (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s)")
ARGS = "E L Λ hLf N hN hΛL w hfe"

CONTROL = (
    "/-- LC49 (615217b5): positive control of `LC_regulator_of_height_scaling`. Multiplication by m ≠ 0 scales\n"
    "canonical heights by m², and the theorem returns a natural number n with n² = (m²)^rank. -/\n"
    "theorem LC_regulator_scaling_mul_int (m : ℤ) (hm : m ≠ 0) :\n"
    "    ∃ n : ℕ, 0 < n ∧ ((m : ℝ) ^ 2) ^ " + RK + " = (n : ℝ) ^ 2 := by\n"
    "  have hd : ((m : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)\n"
    "  obtain ⟨n, hn, h⟩ := LC_regulator_of_height_scaling E E (zsmulAddGroupHom m) ((m : ℝ) ^ 2) hd\n"
    "    (fun P => canonicalHeight_zsmul E P m) rfl\n"
    "  exact ⟨n, hn, mul_right_cancel₀ (regulator_ne_zero E) h⟩\n\n"
    "#print axioms LC_regulator_scaling_mul_int\n\n")

ROOT = (
    "/-- LC49 (615217b5): root number -1 forces ODD rank. -/\n"
    "theorem LC_odd_rank_of_root_number_neg " + BIND + " (hw : w = -1) :\n"
    "    Odd (Module.finrank ℤ E.Point) := by\n"
    "  have h := LC_root_number_parity " + ARGS + "\n"
    "  rw [hw] at h\n"
    "  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp h.symm\n\n"
    "/-- LC49 (615217b5): root number +1 forces EVEN rank. -/\n"
    "theorem LC_even_rank_of_root_number_one " + BIND + " (hw : w = 1) :\n"
    "    Even (Module.finrank ℤ E.Point) := by\n"
    "  have h := LC_root_number_parity " + ARGS + "\n"
    "  rw [hw] at h\n"
    "  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp h.symm\n\n"
    "/-- LC49 (615217b5): ROOT NUMBER -1 GIVES A RATIONAL POINT OF INFINITE ORDER. -/\n"
    "theorem LC_infinite_order_point_of_root_number_neg " + BIND + " (hw : w = -1) :\n"
    "    ∃ P : E.Point, ¬ IsOfFinAddOrder P := by\n"
    "  have hodd := LC_odd_rank_of_root_number_neg " + ARGS + " hw\n"
    "  by_contra hno\n"
    "  push_neg at hno\n"
    "  have h0 : Module.finrank ℤ E.Point = 0 := by\n"
    "    rw [Module.finrank_eq_zero_iff]\n"
    "    intro P\n"
    "    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff P).mp\n"
    "      (FullBSDTower.LC_mem_torsion_of_finAddOrder P (hno P))\n"
    "    exact ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩\n"
    "  rw [h0] at hodd\n"
    "  exact absurd hodd (by simp)\n\n"
    "#print axioms LC_infinite_order_point_of_root_number_neg\n"
    "#print axioms LC_even_rank_of_root_number_one\n\n")


def main() -> int:
    spec = {"tag": "LC49a (cowboy ride volleys 5-6; fire with: bash LC/lc_fire.sh --priv LC49a_fullBSD_Q.lean): root "
                   "number -1 gives a rational point of infinite order; the regulator theorem checked on "
                   "multiplication by m.",
            "edits": [{"old": AH, "new": CONTROL + AH}, {"old": A4, "new": ROOT + A4}]}
    out = os.path.join(HERE, "spec_LC49a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
