"""mk_spec39.py - LC39a spec (after the Gemini brief, route 1): one common denominator for all Γ0(N) loop symbols.

Base LC35e (one kernel error: the Sha formula). Adds, inside the whole proof file:
  FullBSDQ.LCDen.common_den_fg / gamma0_fg   (LC/LCDen1.lean, kernel-clean alone on standard axioms)
  FullBSDQ.S5Period.LC_symbol_mul            the modular symbol of the newform is additive on Γ0(N) loops
  FullBSDQ.S5Period.LC_symbol_common_den     if every loop symbol's real part is a rational multiple of a, then
                                             ONE natural number D makes D * Re(symbol) an integer multiple of a
These are the first two bricks of the denominator bound for L(E,1)/Ω by Manin's Hecke identity.
usage: python -u LC/mk_spec39.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A2 = "/-- S5_117 (period-lattice step, Galois half):"
F = "(f : UpperHalfPlane → ℂ)"
SL = "Matrix.SpecialLinearGroup (Fin 2) ℤ"

SYMBOL = (
    "/-- LC39 (615217b5): the modular symbol of a newform with trivial character is ADDITIVE on Γ0(N) loops. -/\n"
    "theorem LC_symbol_mul (f : Newform) (hf1 : f.eps = 1) (γ δ : " + SL + ")\n"
    "    (hγ : γ ∈ Gamma0 f.level) (hδ : δ ∈ Gamma0 f.level) :\n"
    "    symbol (γ * δ) " + F + " = symbol γ " + F + " + symbol δ " + F + " := by\n"
    "  have hinv := inv_gamma0' f hf1\n"
    "  have hgl : Global (2 : ℤ) " + F + " := Newform.global f\n"
    "  have h1 := hgl.period hinv ((Gamma0 f.level).mul_mem hγ hδ) UpperHalfPlane.I\n"
    "  have h2 := hgl.period hinv hγ (δ • UpperHalfPlane.I)\n"
    "  have h3 := hgl.period hinv hδ UpperHalfPlane.I\n"
    "  rw [mul_smul, h2, h3] at h1\n"
    "  linear_combination -h1\n\n"
    "/-- LC39: ONE denominator for the real parts of ALL Γ0(N) loop symbols. If each is a rational multiple of `a`,\n"
    "then a single natural number D makes every D * Re(symbol) an INTEGER multiple of `a` (Γ0(N) is finitely\n"
    "generated and the symbol is a homomorphism on it). -/\n"
    "theorem LC_symbol_common_den (f : Newform) (hf1 : f.eps = 1) [NeZero f.level] (a : ℝ)\n"
    "    (hrat : ∀ γ ∈ Gamma0 f.level, ∃ q : ℚ, (symbol γ " + F + ").re = (q : ℝ) * a) :\n"
    "    ∃ D : ℕ, D ≠ 0 ∧ ∀ γ ∈ Gamma0 f.level,\n"
    "      ∃ n : ℤ, (D : ℝ) * (symbol γ " + F + ").re = (n : ℝ) * a := by\n"
    "  let φ : Gamma0 f.level →* Multiplicative ℝ := MonoidHom.mk'\n"
    "    (fun γ => Multiplicative.ofAdd (symbol (γ : " + SL + ") " + F + ").re)\n"
    "    (fun γ δ => by\n"
    "      rw [← ofAdd_add, Subgroup.coe_mul, LC_symbol_mul f hf1 _ _ γ.2 δ.2, Complex.add_re])\n"
    "  obtain ⟨D, hD, hall⟩ := FullBSDQ.LCDen.common_den_fg φ a (fun g => hrat g.1 g.2)\n"
    "  exact ⟨D, hD, fun γ hγ => hall ⟨γ, hγ⟩⟩\n\n")


def main() -> int:
    den = io.open(os.path.join(HERE, "LCDen1.lean"), encoding="utf-8").read()
    den = "".join(l for l in den.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    edits = [{"old": A1, "new": den.strip("\n") + "\n\n" + A1}, {"old": A2, "new": SYMBOL + A2}]
    tag = ("LC39a (route 1 of the Gemini brief; fire with: bash LC/lc_fire.sh --priv LC39a_fullBSD_Q.lean): the "
           "newform's symbol is additive on Gamma0(N) loops, Gamma0(N) is finitely generated, so ONE denominator "
           "serves the real parts of all loop symbols.")
    out = os.path.join(HERE, "spec_LC39a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
              ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
