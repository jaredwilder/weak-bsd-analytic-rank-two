"""mk_spec57.py - LC57a spec (cowboy ride, volley 14): THE FAST-CONVERGING FORMULA FOR L(E,1).

Base LC56a. Adds:
  LCFricke1 block      symbol(S) f = (1 + w) * F(i/sqrt N) = (1 + w) * sum_d (a_d/d) exp(-2 pi d / sqrt N), w = +-1
                       (LC/LCFricke1.lean, kernel-clean alone on standard axioms)
  LC_L1_series         every elliptic curve over Q, with f its newform of level N and Fricke sign w = +-1:
                           L(E,1) = (1 + w) * sum_{d >= 1} (a_d / d) * exp(-2 pi d / sqrt N)
                       and  w = -1  =>  L(E,1) = 0  =>  the rank is not zero.
usage: python -u LC/mk_spec57.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A0 = "/-- LC41: the Mazur-Tate element of level `m`, built from the cusp symbols at a/m. -/"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
T = "OAI.NumberTheory.Transcendence."
SYM = M + "symbol"
SER = ("∑' d : ℕ, (E.LFunction d : ℂ) / d *\n"
       "          Complex.exp (-(2 * (Real.pi : ℂ) * d / (Real.sqrt f.level : ℂ)))")

THM = (
    "/-- LC57 (615217b5): THE FAST-CONVERGING FORMULA FOR L(E,1), for every elliptic curve over ℚ. With f the curve's\n"
    "newform of level N and w = ±1 its Fricke sign:  L(E,1) = (1 + w) * Σ_{d ≥ 1} (a_d / d) * exp(-2π d / √N).\n"
    "If w = -1 then L(E,1) = 0 and the rank of E(ℚ) is not zero. -/\n"
    "theorem LC_L1_series (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ f : " + M + "Newform, (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧ (f.w = 1 ∨ f.w = -1) ∧\n"
    "      LD 1 = (1 + f.w) * " + SER + " ∧\n"
    "      (f.w = -1 → LD 1 = 0) ∧ (f.w = -1 → Module.finrank ℤ E.Point ≠ 0) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := " + T + "Modularity.EC.ModularityTheorem.assembled E\n"
    "  haveI : " + M + "GaloisTheory := " + M + "GaloisTheory.assembled\n"
    "  haveI : " + M + "FrickeTheory := " + M + "FrickeTheory.assembled\n"
    "  have hbar : f.bar = f := " + M + "GaloisTheory.a_injective\n"
    "    (funext fun n => by rw [" + M + "Newform.bar_a, hfa n]; simp)\n"
    "  have hL1 : LD 1 = " + SYM + " ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link E f hfa LD hLD\n"
    "  have hser := FullBSDQ.LCFricke.symbol_S_eq_series f hbar\n"
    "  have hw := FullBSDQ.LCFricke.w_eq_one_or_neg_one f hbar\n"
    "  have hzero : f.w = -1 → " + SYM + " ModularGroup.S f = 0 := fun hneg => by\n"
    "    rw [hser, hneg]\n"
    "    ring\n"
    "  refine ⟨f, hfa, hf1, hw, ?_, fun hneg => ?_, fun hneg => ?_⟩\n"
    "  · rw [hL1, hser]\n"
    "    congr 1\n"
    "    exact tsum_congr (fun d => by rw [hfa d])\n"
    "  · rw [hL1]\n"
    "    exact hzero hneg\n"
    "  · intro h0\n"
    "    exact (LC_rank_zero_iff_symbol_ne_zero E f hfa).mp h0 (hzero hneg)\n\n"
    "#print axioms LC_L1_series\n\n")


def main() -> int:
    fr = io.open(os.path.join(HERE, "LCFricke1.lean"), encoding="utf-8").read()
    fr = "".join(l for l in fr.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC57a (cowboy ride volley 14; fire with: bash LC/lc_fire.sh --priv LC57a_fullBSD_Q.lean): "
                   "L(E,1) = (1 + w) * sum (a_d/d) exp(-2 pi d / sqrt N), w the Fricke sign; w = -1 forces "
                   "L(E,1) = 0 and positive rank.",
            "edits": [{"old": A0, "new": fr.strip("\n") + "\n\n" + A0}, {"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC57a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
