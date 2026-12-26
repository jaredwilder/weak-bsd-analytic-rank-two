"""mk_spec47.py - LC47a / LC47b specs (cowboy ride, volley 3): THE PARITY OF THE RANK.

Base LC46a. Adds:
  LCPar1 block                 the root number of a functional equation is (-1)^(order of vanishing at the centre)
                               (LC/LCPar1.lean, kernel-clean alone on standard axioms)
  LC_root_number_parity        every elliptic curve over Q: for ANY completed L-function with functional equation
                               Lambda(2 - s) = w Lambda(s), the root number is  w = (-1)^rank
                               (library: order of vanishing = rank, BSD.RADCOM.main)
  LC47b only, one more import (RankCircuits.XL.EC.Endgame, the library's completion-exists theorem):
  LC_parity_of_rank            every elliptic curve over Q HAS such a completion, with w = (-1)^rank
usage: python -u LC/mk_spec47.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
FE = ("(∀ s : ℂ, 0 < s.re → Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)")

PAR = (
    "/-- LC47 (615217b5): THE PARITY OF THE RANK. For every elliptic curve over ℚ and ANY completed L-function with\n"
    "functional equation Λ(2 - s) = w Λ(s), the root number is w = (-1)^rank. -/\n"
    "theorem LC_root_number_parity (E : Affine ℚ) [E.IsElliptic] (L Λ : ℂ → ℂ)\n"
    "    (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (N : ℕ) (hN : 0 < N)\n"
    "    (hΛL : ∀ s : ℂ, 0 < s.re →\n"
    "      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)\n"
    "    (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s) :\n"
    "    w = (-1) ^ Module.finrank ℤ E.Point := by\n"
    "  obtain ⟨-, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "  obtain ⟨a, ha, hr⟩ := hrank L hLf\n"
    "  change Module.rank ℤ E.Point = (a : Cardinal) at hr\n"
    "  have hf := Module.finrank_eq_of_rank_eq hr\n"
    "  rw [hf]\n"
    "  exact FullBSDQ.LCPar.root_number_eq_neg_one_pow L Λ (hLf.1.analyticAt 1) N hN hΛL w hfe a ha\n\n"
    "#print axioms LC_root_number_parity\n\n")

ALL = (
    "/-- LC47 (615217b5): every elliptic curve over ℚ has a completed L-function with a functional equation whose root\n"
    "number is (-1)^rank. -/\n"
    "theorem LC_parity_of_rank (E : Affine ℚ) [E.IsElliptic] :\n"
    "    ∃ (L Λ : ℂ → ℂ) (N : ℕ) (w : ℂ), OAI.NumberTheory.EllipticRank.IsLFunction E L ∧ Differentiable ℂ Λ ∧\n"
    "      0 < N ∧ " + FE + " ∧\n"
    "      (∀ s : ℂ, Λ (2 - s) = w * Λ s) ∧ w = (-1) ^ Module.finrank ℤ E.Point := by\n"
    "  obtain ⟨L, Λ, hLf, hΛ, ⟨N, hN, hΛL⟩, ⟨w, -, hfe⟩⟩ :=\n"
    "    OAI.NumberTheory.RankCircuits.XL.EC.completionExistence E inferInstance\n"
    "  have hLf' : OAI.NumberTheory.EllipticRank.IsLFunction E L := ⟨hLf.1, fun s hs => hLf.2 s hs⟩\n"
    "  exact ⟨L, Λ, N, w, hLf', hΛ, hN, hΛL, hfe, LC_root_number_parity E L Λ hLf' N hN hΛL w hfe⟩\n\n"
    "#print axioms LC_parity_of_rank\n\n")


def write(name: str, spec: dict) -> None:
    out = os.path.join(HERE, name)
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", name)


def main() -> int:
    par = io.open(os.path.join(HERE, "LCPar1.lean"), encoding="utf-8").read()
    par = "".join(l for l in par.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    block = {"old": A1, "new": par.strip("\n") + "\n\n" + A1}
    fire = "fire with: bash LC/lc_fire.sh --priv LC47a_fullBSD_Q.lean LC47b_fullBSD_Q.lean"
    write("spec_LC47a.json", {
        "tag": "LC47a (cowboy ride volley 3; " + fire + "): the root number of any completed L-function of the "
               "curve is (-1)^rank.",
        "edits": [block, {"old": A4, "new": PAR + A4}]})
    write("spec_LC47b.json", {
        "tag": "LC47b (cowboy ride volley 3; " + fire + "): LC47a, and every curve HAS such a completion (library "
               "completionExistence), so w = (-1)^rank with nothing assumed.",
        "imports": ["OAI.NumberTheory.RankCircuits.XL.EC.Endgame"],
        "edits": [block, {"old": A4, "new": PAR + ALL + A4}]})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
