"""mk_spec65.py - LC65a spec (cowboy ride, volley 22): RANK AT LEAST TWO, READ OFF THE NEWFORM.

Base LC64a. For ANY newform f with the curve's coefficients (not an existential witness):
  LCRoot.LC_fricke_sign        f.w = (-1)^rank                       (the newform of a curve is unique)
  LCRoot.LC_rank_ge_two        f.w = 1 and symbol(S) f = 0   =>   rank >= 2
  LCRoot.LC_rank_odd           f.w = -1                      =>   rank is odd (so at least 1)
usage: python -u LC/mk_spec65.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
RK = "Module.finrank ℤ E.Point"
BIND = ("(E : Affine ℚ) [E.IsElliptic] (f : Newform)\n"
        "    (hfa : ∀ n, f.a n = (E.LFunction n : ℂ))")

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC65 (615217b5): for ANY newform with the curve's coefficients, the Fricke sign is (-1)^rank. -/\n"
    "theorem LC_fricke_sign " + BIND + " :\n"
    "    f.w = (-1 : ℂ) ^ " + RK + " := by\n"
    "  obtain ⟨⟨L, hLf, -⟩, -⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "  obtain ⟨g, hga, -, hgw, -⟩ := LC_fricke_sign_and_series E L hLf\n"
    "  haveI : GaloisTheory := GaloisTheory.assembled\n"
    "  have hfg : g = f := GaloisTheory.a_injective (funext fun n => by rw [hga n, hfa n])\n"
    "  rw [← hfg]\n"
    "  exact hgw\n\n"
    "/-- LC65 (615217b5): RANK AT LEAST TWO. If the newform's Fricke sign is +1 and its modular symbol from 0 to ∞\n"
    "vanishes, then the rank of E(ℚ) is at least 2. -/\n"
    "theorem LC_rank_ge_two " + BIND + " (hw : f.w = 1)\n"
    "    (h0 : symbol ModularGroup.S f = 0) : 2 ≤ " + RK + " := by\n"
    "  have hsign := LC_fricke_sign E f hfa\n"
    "  rw [hw] at hsign\n"
    "  have heven : Even (" + RK + ") :=\n"
    "    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign.symm\n"
    "  have hne : " + RK + " ≠ 0 := fun h =>\n"
    "    (FullBSDQ.LC_rank_zero_iff_symbol_ne_zero E f hfa).mp h h0\n"
    "  obtain ⟨k, hk⟩ := heven\n"
    "  omega\n\n"
    "/-- LC65 (615217b5): if the newform's Fricke sign is -1 the rank is odd. -/\n"
    "theorem LC_rank_odd " + BIND + " (hw : f.w = -1) :\n"
    "    Odd (" + RK + ") := by\n"
    "  have hsign := LC_fricke_sign E f hfa\n"
    "  rw [hw] at hsign\n"
    "  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign.symm\n\n"
    "#print axioms LC_rank_ge_two\n"
    "#print axioms LC_rank_odd\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC65a (cowboy ride volley 22; fire with: bash LC/lc_fire.sh --priv LC65a_fullBSD_Q.lean): Fricke "
                   "sign of any newform of the curve = (-1)^rank; sign +1 with vanishing symbol(S) gives rank >= 2.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC65a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
