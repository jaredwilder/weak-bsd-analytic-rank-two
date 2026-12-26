"""mk_spec44.py - LC44a spec (Gemini answer, route 1, the curve-level statement): THE DENOMINATOR OF L(E,1)/period.

Base LC43a. Adds LC_rank0_value_den, on the SAME hypothesis as the file's S5_rank0_rational (the period statement:
every Gamma0(N) loop symbol of the curve's newform has real part in Q * period):
    there are a rational t, a level N != 0 and a natural number D != 0 with
        Re L(1) = t * period      and      t.den | D * (a_p - (p + 1))   for EVERY prime p = 1 mod N.
Pieces: modularity (library), period_link (L(1) = {S}_f), S5_rank0_rational, LC_S_symbol_den_rat.
The period statement is a hypothesis here; the main proof establishes it inside its own body.
usage: python -u LC/mk_spec44.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ANCHOR = "/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once."
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
THM = (
    "/-- LC44 (615217b5): THE DENOMINATOR OF L(E,1)/period. From the period statement (every Γ0(N) loop symbol of the\n"
    "curve's newform has real part in ℚ * period): Re L(1) = t * period with t rational, and ONE natural number D such\n"
    "that the denominator of t divides D * (a_p - (p + 1)) for every prime p = 1 mod N. -/\n"
    "theorem LC_rank0_value_den (ED : WeierstrassCurve ℚ) [ED.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction ED LD) (hΩ : ED.period ≠ 0)\n"
    "    (hper : ∀ f : " + M + "Newform, (∀ n, f.a n = (ED.LFunction n : ℂ)) → f.eps = 1 →\n"
    "      ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ q : ℚ, (" + M + "symbol γ f).re = q * ED.period) :\n"
    "    ∃ (t : ℚ) (N D : ℕ), N ≠ 0 ∧ D ≠ 0 ∧ (LD 1).re = t * ED.period ∧\n"
    "      ∀ p : ℕ, p.Prime → (p : ZMod N) = 1 → (t.den : ℤ) ∣ (D : ℤ) * (ED.LFunction p - ((p : ℤ) + 1)) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled ED\n"
    "  obtain ⟨t, ht⟩ := S5_rank0_rational ED LD hLD hper\n"
    "  have hL1 : LD 1 = " + M + "symbol ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link ED f hfa LD hLD\n"
    "  have hS0 : (" + M + "symbol ModularGroup.S f).re = (t : ℝ) * ED.period := by\n"
    "    rw [← hL1]\n"
    "    exact ht\n"
    "  obtain ⟨D, hD, hall⟩ := LC_S_symbol_den_rat ED f hfa hf1 ED.period hΩ (hper f hfa hf1) t hS0\n"
    "  have hN : f.level ≠ 0 := by\n"
    "    have := " + M + "Newform.level_ge_five f\n"
    "    omega\n"
    "  exact ⟨t, f.level, D, hN, hD, ht, hall⟩\n\n")


def main() -> int:
    tag = ("LC44a (Gemini answer route 1, curve-level; fire with: bash LC/lc_fire.sh --priv LC44a_fullBSD_Q.lean): "
           "from the period statement, the denominator of L(E,1)/period divides D * (a_p - (p+1)) for every prime "
           "p = 1 mod N.")
    out = os.path.join(HERE, "spec_LC44a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": ANCHOR, "new": THM + ANCHOR}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
