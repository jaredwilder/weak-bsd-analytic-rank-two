"""mk_spec67.py - LC67a spec (cowboy ride, volley 24): THE INVERSION LAW ON THE AXIS, AND RANK AT LEAST THREE.

Base LC66a. For any newform f with the curve's coefficients, M = f.level, r = rank:
  LCRoot.LC_axis_inversion    f(i/(M y)) = (-1)^r * M * y^2 * f(i y)   for every y > 0
                              (library FrickeTheory.transform with the sign of volley 22)
  LCRoot.LC_rank_ge_three     f.w = -1 and the first log-moment M_1 = 0   =>   rank >= 3
usage: python -u LC/mk_spec67.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
T = "OAI.NumberTheory.Transcendence."
RK = "Module.finrank ℤ E.Point"
AX = "FullBSDQ.LCLevel.ax"
LV = "(f.level : ℝ)"
LVC = "(f.level : ℂ)"
BIND = ("(E : Affine ℚ) [E.IsElliptic] (f : Newform)\n"
        "    (hfa : ∀ n, f.a n = (E.LFunction n : ℂ))")
M1 = "(∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ 1 * f (Cadence.ray (√(f.level : ℝ)) x))"

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC67 (615217b5): THE INVERSION LAW ON THE AXIS. For any newform f with the curve's coefficients, M its\n"
    "level and r the rank:  f(i/(M y)) = (-1)^r * M * y² * f(i y)  for every y > 0. -/\n"
    "theorem LC_axis_inversion " + BIND + " {y : ℝ} (hy : 0 < y) :\n"
    "    (f : ℍ → ℂ) (" + AX + " (1 / (" + LV + " * y))) =\n"
    "      (-1 : ℂ) ^ " + RK + " * " + LVC + " * (y : ℂ) ^ 2 * (f : ℍ → ℂ) (" + AX + " y) := by\n"
    "  haveI : GaloisTheory := GaloisTheory.assembled\n"
    "  haveI : FrickeTheory :=\n"
    "    @FrickeTheory.assemblyStep (@" + T + "MixedTate.Elliptic.QGalois.assembled) (@Weight.Theory.assembled)\n"
    "  have hbar : f.bar = f := GaloisTheory.a_injective\n"
    "    (funext fun n => by rw [Newform.bar_a, hfa n]; simp)\n"
    "  have ht := FrickeTheory.transform f (" + AX + " y)\n"
    "  rw [hbar, FullBSDQ.LCLevel.ax_coe hy, LC_fricke_sign E f hfa] at ht\n"
    "  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'\n"
    "  have hN0 : " + LVC + " ≠ 0 := Nat.cast_ne_zero.mpr f.positive.ne'\n"
    "  have hden : " + LVC + " * (Complex.I * (y : ℂ)) ≠ 0 :=\n"
    "    mul_ne_zero hN0 (mul_ne_zero Complex.I_ne_zero hy0)\n"
    "  have e : (-1 : ℂ) / (" + LVC + " * (Complex.I * (y : ℂ))) =\n"
    "      Complex.I * (((1 / (" + LV + " * y) : ℝ)) : ℂ) := by\n"
    "    rw [div_eq_iff hden]\n"
    "    have hcast : (((1 / (" + LV + " * y) : ℝ)) : ℂ) = 1 / (" + LVC + " * (y : ℂ)) := by\n"
    "      first\n"
    "        | (push_cast; done)\n"
    "        | (push_cast; ring)\n"
    "    rw [hcast]\n"
    "    have h1 : (" + LVC + " * (y : ℂ)) * (1 / (" + LVC + " * (y : ℂ))) = 1 :=\n"
    "      mul_one_div_cancel (mul_ne_zero hN0 hy0)\n"
    "    calc (-1 : ℂ) = (Complex.I * Complex.I) * ((" + LVC + " * (y : ℂ)) * (1 / (" + LVC + " * (y : ℂ)))) := by\n"
    "          rw [h1, Complex.I_mul_I, mul_one]\n"
    "      _ = Complex.I * (1 / (" + LVC + " * (y : ℂ))) * (" + LVC + " * (Complex.I * (y : ℂ))) := by ring\n"
    "  rw [e] at ht\n"
    "  have hI : (Complex.I * (y : ℂ)) ^ 2 = -((y : ℂ) ^ 2) := by\n"
    "    rw [mul_pow, Complex.I_sq]\n"
    "    ring\n"
    "  rw [hI] at ht\n"
    "  have hax : " + AX + " (1 / (" + LV + " * y)) =\n"
    "      ofComplex (Complex.I * (((1 / (" + LV + " * y) : ℝ)) : ℂ)) := rfl\n"
    "  rw [hax, ht]\n"
    "  ring\n\n"
    "/-- LC67 (615217b5): RANK AT LEAST THREE. If the newform's Fricke sign is -1 and its first log-moment vanishes,\n"
    "the rank of E(ℚ) is at least 3. -/\n"
    "theorem LC_rank_ge_three (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) (f : Newform)\n"
    "    (hfa : ∀ n, f.a n = (E.LFunction n : ℂ)) (hw : f.w = -1)\n"
    "    (hM1 : " + M1 + " = 0) : 3 ≤ " + RK + " := by\n"
    "  have hodd := LC_rank_odd E f hfa hw\n"
    "  have hmom := (LC_moments_at_level E LD hLD f hfa).1 1\n"
    "  have h1 : " + RK + " ≠ 1 := fun h => (hmom.mp h.symm).2 hM1\n"
    "  obtain ⟨k, hk⟩ := hodd\n"
    "  omega\n\n"
    "#print axioms LC_axis_inversion\n"
    "#print axioms LC_rank_ge_three\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC67a (cowboy ride volley 24; fire with: bash LC/lc_fire.sh --priv LC67a_fullBSD_Q.lean): "
                   "f(i/(M y)) = (-1)^rank * M * y^2 * f(i y); Fricke sign -1 with vanishing first log-moment gives "
                   "rank >= 3.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC67a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
