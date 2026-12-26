"""mk_spec45.py - LC45a / LC45b specs: THE PERIOD STATEMENT LIFTED OUT OF THE MAIN PROOF.

Base LC44a. The main proof establishes the period statement (every Gamma0(N) loop symbol of a curve's newform has
real part in Q * period, for EVERY curve over Q) inside one long term handed to `refine (fun hPR => ?_) (...)`.
This builder lifts that term VERBATIM (balanced-parenthesis cut of the base file, no retyping) into
    theorem LC_period_statement
and adds, with no hypothesis beyond "LD is the L-function of ED":
    theorem LC_rank0_value_den_all    Re L(1) = t * period, t rational, and t.den | D * (a_p - (p+1)) for every
                                      prime p = 1 mod N.
  LC45a  the two theorems added, main proof untouched.
  LC45b  the same, and the main proof now CALLS LC_period_statement in place of its own copy of the term.
usage: python -u LC/mk_spec45.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.join(os.path.dirname(HERE), "LC44a_fullBSD_Q.lean")
HEAD = "  refine (fun hPR => ?_) "
ANCHOR = ("set_option maxHeartbeats 1600000 in\n"
          "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
T = ("∀ (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform), (∀ n, f.a n = (C.LFunction n : ℂ)) → "
     "f.eps = 1 → ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ q : ℚ, (" + M + "symbol γ f).re = q * C.period")
EMB = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"


def group() -> str:
    """The balanced-parenthesis term the main proof hands to its refine, cut verbatim from the base file."""
    lines = [ln for ln in io.open(BASE, encoding="utf-8").read().split("\n") if ln.startswith(HEAD + "(((fun hanc")]
    if len(lines) != 1:
        raise SystemExit("REFUSED: expected exactly one period-statement line in the base, found %d" % len(lines))
    s = lines[0][len(HEAD):]
    depth = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                if i != len(s) - 1:
                    raise SystemExit("REFUSED: the term does not span the whole line (ends at %d of %d)" % (i, len(s)))
                break
    else:
        raise SystemExit("REFUSED: unbalanced parentheses")
    if not s.endswith(" : " + T + ")"):
        raise SystemExit("REFUSED: the term's type ascription is not the period statement")
    return s


def thms(g: str) -> str:
    return (
        "set_option maxHeartbeats 1600000 in\n"
        "/-- LC45 (615217b5): THE PERIOD STATEMENT, for every elliptic curve over ℚ. Every Γ0(N) loop symbol of the\n"
        "curve's newform has real part in ℚ * period. The term is the main proof's own, lifted verbatim. -/\n"
        "theorem LC_period_statement : " + T + " :=\n  " + g + "\n\n"
        "/-- LC45 (615217b5): THE DENOMINATOR OF L(E,1)/period, for every elliptic curve over ℚ, no hypothesis left.\n"
        "Re L(1) = t * period with t rational, and ONE natural number D such that the denominator of t divides\n"
        "D * (a_p - (p + 1)) for every prime p = 1 mod N. -/\n"
        "theorem LC_rank0_value_den_all (ED : WeierstrassCurve ℚ) [ED.IsElliptic] (LD : ℂ → ℂ)\n"
        "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction ED LD) :\n"
        "    ∃ (t : ℚ) (N D : ℕ), N ≠ 0 ∧ D ≠ 0 ∧ (LD 1).re = t * ED.period ∧\n"
        "      ∀ p : ℕ, p.Prime → (p : ZMod N) = 1 → (t.den : ℤ) ∣ (D : ℤ) * (ED.LFunction p - ((p : ℤ) + 1)) := by\n"
        "  have hΩ : ED.period ≠ 0 := by\n"
        "    obtain ⟨u, hu, hpe⟩ := FullBSDQ.S5_period_eq (ED : WeierstrassCurve.Affine ℚ)\n"
        "    have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'\n"
        "    have hpos : (0 : ℝ) < 2 * ∫ (x : ℝ), (ED.map " + EMB + ").realPeriodIntegrand x := by\n"
        "      have h := FullBSDTower.realPeriod_pos (ED.map " + EMB + ")\n"
        "        (FullBSDTower.realPeriodIntegrand_integrable _\n"
        "          (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr ED.isUnit_Δ.ne_zero))\n"
        "      unfold WeierstrassCurve.realPeriod at h\n"
        "      exact h\n"
        "    rw [hpe]\n"
        "    exact mul_ne_zero hu0 hpos.ne'\n"
        "  exact LC_rank0_value_den ED LD hLD hΩ (fun f hfa hf1 => LC_period_statement ED f hfa hf1)\n\n")


def write(name: str, tag: str, edits: list) -> None:
    out = os.path.join(HERE, name)
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
              ensure_ascii=False, indent=1)
    print("WROTE", name)


def main() -> int:
    g = group()
    add = {"old": ANCHOR, "new": thms(g) + ANCHOR}
    call = {"old": HEAD + g, "new": HEAD + "(@LC_period_statement)"}
    write("spec_LC45a.json",
          "LC45a (fire with: bash LC/lc_fire.sh --priv LC45a_fullBSD_Q.lean LC45b_fullBSD_Q.lean): the period "
          "statement lifted verbatim into LC_period_statement; the denominator of L(E,1)/period with no hypothesis "
          "(LC_rank0_value_den_all).", [add])
    write("spec_LC45b.json",
          "LC45b (fire with: bash LC/lc_fire.sh --priv LC45a_fullBSD_Q.lean LC45b_fullBSD_Q.lean): LC45a, and the "
          "main proof now calls LC_period_statement in place of its own copy of the term.", [call, add])
    print("term chars", len(g))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
