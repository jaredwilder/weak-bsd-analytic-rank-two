"""mk_spec54.py - LC54a spec (cowboy ride, volley 11): L(E,1) AGAINST THE BSD PERIOD, EVERY CONSTANT NAMED.

Base LC53a. For every elliptic curve over Q with newform f, there are an integer D != 0 (the constant of the
modular parametrization on the curve's own lattice), the generator aR > 0 of the lattice's real points, and
rationals k in {1, 2} and u > 0 with
        period = u * k * aR                                  (the period in the BSD formula)
        2 * D * (a_p - (p + 1)) * Re L(E,1) = n * aR         for an integer n, every prime p = 1 mod N.
So  2 * D * u * k * (a_p - (p + 1)) * L(E,1) / period  is an integer.
The real-period count (the whole real integral is aR/2 or aR) is the main proof's own text, cut verbatim from
LC_period_statement in the base file; only the final case split is restated with k made explicit.
usage: python -u LC/mk_spec54.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.join(os.path.dirname(HERE), "LC53a_fullBSD_Q.lean")
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
T = "OAI.NumberTheory.Transcendence."
SYM = M + "symbol"
SL = "Matrix.SpecialLinearGroup (Fin 2) ℤ"
EMB = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
INT = "(∫ (x : ℝ), (C.map " + EMB + ").realPeriodIntegrand x)"
APC = "(((C.LFunction p : ℤ) : ℂ) - ((p : ℂ) + 1))"
APR = "(((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1))"


def cut(s: str, a: str, b: str, skip: int = 0) -> str:
    if s.count(a) != 1 or s.count(b) != 1:
        raise SystemExit("REFUSED: marker count a=%d b=%d for %r .. %r" % (s.count(a), s.count(b), a[:40], b[:40]))
    i, j = s.index(a) + skip, s.index(b)
    if not i < j:
        raise SystemExit("REFUSED: markers out of order")
    return s[i:j]


def pieces():
    lines = [ln for ln in io.open(BASE, encoding="utf-8").read().split("\n") if ln.startswith("  (((fun hanc")]
    if len(lines) != 1:
        raise SystemExit("REFUSED: expected one LC_period_statement body line, found %d" % len(lines))
    s = lines[0]
    pre = cut(s, "obtain ⟨Mc, hMs, hMg2, hMg3⟩ := FullBSDQ.LC_curve_pair", "have hRest : ").rstrip().rstrip(";")
    rc = cut(s, "rcases FullBSDQ.LC_below_zero_or_tail", " with h | h; exact ⟨0, by rw [h]; simp⟩")
    ws = cut(s, "rw [FullBSDQ.LC_whole_split", ", hk, hTail]; push_cast; ring); have hB5", skip=4)
    return pre, rc, ws


def thm(pre: str, rc: str, ws: str) -> str:
    return (
        "set_option maxHeartbeats 1600000 in\n"
        "/-- LC54 (615217b5): L(E,1) AGAINST THE BSD PERIOD, every constant named. D is the constant of the modular\n"
        "parametrization on the curve's lattice, aR the generator of the lattice's real points, period = u * k * aR\n"
        "with k = 1 or 2 and u > 0 rational, and 2 * D * (a_p - (p + 1)) * Re L(E,1) is an integer multiple of aR for\n"
        "every prime p = 1 mod N. -/\n"
        "theorem LC_L1_real_period (C : WeierstrassCurve ℚ) [C.IsElliptic] (LD : ℂ → ℂ)\n"
        "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction C LD) :\n"
        "    ∃ (f : " + M + "Newform) (D : ℤ) (aR : ℝ) (k u : ℚ), (∀ n, f.a n = (C.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
        "      D ≠ 0 ∧ 0 < aR ∧ (k = 1 ∨ k = 2) ∧ 0 < u ∧ C.period = (u : ℝ) * (k : ℝ) * aR ∧\n"
        "      ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
        "        ∃ n : ℤ, 2 * ((D : ℝ) * " + APR + " * (LD 1).re) = (n : ℝ) * aR := by\n"
        "  obtain ⟨f, hf1, hfa⟩ := " + T + "Modularity.EC.ModularityTheorem.assembled C\n"
        "  haveI hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic := inferInstance\n"
        "  obtain ⟨τ, ⟨σ⟩⟩ := " + T + "Modularity.EC.exists_short\n"
        "    (⟨C.map (algebraMap ℚ ℂ)⟩ : " + T + "Modularity.EC ℂ)\n"
        "  " + pre + "\n"
        "  have hCount2 : " + INT + " = aR / 2 ∨ " + INT + " = aR := by\n"
        "    " + rc + " with h | h\n"
        "    · left\n"
        "      rw [" + ws + ", h, hTail, zero_add]\n"
        "    · right\n"
        "      rw [" + ws + ", h, hTail]\n"
        "      ring\n"
        "  obtain ⟨u, hu, hpe⟩ := FullBSDQ.S5_period_eq (C : WeierstrassCurve.Affine ℚ)\n"
        "  have hk : ∃ k : ℚ, (k = 1 ∨ k = 2) ∧ C.period = (u : ℝ) * (k : ℝ) * aR := by\n"
        "    rcases hCount2 with h | h\n"
        "    · exact ⟨1, Or.inl rfl, by rw [hpe, h]; push_cast; ring⟩\n"
        "    · exact ⟨2, Or.inr rfl, by rw [hpe, h]; push_cast; ring⟩\n"
        "  obtain ⟨k, hk12, hkper⟩ := hk\n"
        "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
        "  let φ : CongruenceSubgroup.Gamma0 f.level →* Multiplicative ℂ := MonoidHom.mk'\n"
        "    (fun γ => Multiplicative.ofAdd (" + SYM + " (γ : " + SL + ") (f : UpperHalfPlane → ℂ)))\n"
        "    (fun γ δ => by\n"
        "      rw [← ofAdd_add, Subgroup.coe_mul, FullBSDQ.S5Period.LC_symbol_mul f hf1 _ _ γ.2 δ.2])\n"
        "  obtain ⟨D, hD, hallφ⟩ := FullBSDQ.LCLat.ratSpan_common_fg φ Mc.lattice\n"
        "    (fun g => LC_symbol_ratSpan C f hfa hf1 Mc hMg2 hMg3 g.1)\n"
        "  have hall : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (D : ℂ) * " + SYM + " γ f ∈ Mc.lattice :=\n"
        "    fun γ hγ => hallφ ⟨γ, hγ⟩\n"
        "  have hL1 : LD 1 = " + SYM + " ModularGroup.S f :=\n"
        "    FullBSDQ.Formalizer.PeriodLink.period_link C f hfa LD hLD\n"
        "  refine ⟨f, D, aR, k, u, hfa, hf1, hD, haR, hk12, hu, hkper, fun p hp hc => ?_⟩\n"
        "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc ModularGroup.S\n"
        "  have hMD := hrelM f dvd_rfl\n"
        "  have hmem : (D : ℂ) * " + APC + " * LD 1 ∈ Mc.lattice := by\n"
        "    have e : (D : ℂ) * " + APC + " * LD 1 = ∑ i, (D : ℂ) * " + SYM + " (δM i) f := by\n"
        "      rw [hL1, ← Finset.mul_sum, ← hMD, hfa]\n"
        "      ring\n"
        "    rw [e]\n"
        "    exact Submodule.sum_mem _ (fun i _ => hall (δM i) (CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)))\n"
        "  have hsum := Mc.lattice.add_mem hmem ((hMconj _).mpr hmem)\n"
        "  have hcast : (D : ℂ) * " + APC + " = (((D : ℝ) * " + APR + " : ℝ) : ℂ) := by\n"
        "    push_cast\n"
        "    ring\n"
        "  have hre : ((D : ℂ) * " + APC + " * LD 1).re = (D : ℝ) * " + APR + " * (LD 1).re := by\n"
        "    rw [hcast, Complex.re_ofReal_mul]\n"
        "  rw [Complex.add_conj, hre] at hsum\n"
        "  obtain ⟨n, hn⟩ := (hcyc _).mp hsum\n"
        "  exact ⟨n, hn⟩\n\n"
        "#print axioms LC_L1_real_period\n\n")


def main() -> int:
    pre, rc, ws = pieces()
    spec = {"tag": "LC54a (cowboy ride volley 11; fire with: bash LC/lc_fire.sh --priv LC54a_fullBSD_Q.lean): "
                   "period = u * k * aR with k in {1,2}, and 2 * D * (a_p - (p+1)) * Re L(E,1) is an integer multiple "
                   "of aR, D the constant of the modular parametrization.",
            "edits": [{"old": A4, "new": thm(pre, rc, ws) + A4}]}
    out = os.path.join(HERE, "spec_LC54a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), "pre", len(pre), "rc", len(rc), "ws", len(ws))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
