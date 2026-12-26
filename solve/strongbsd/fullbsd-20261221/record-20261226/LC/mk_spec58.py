"""mk_spec58.py - LC58a spec (cowboy ride, volley 15): THE FRICKE SIGN IS (-1)^rank.

Base LC57b. The library's completed L-function of a curve is the Mellin transform of its modular form F of level N,
with functional-equation sign w where F | W_N = -w F (Cadence.fe). Volley 3 proved w = (-1)^rank for ANY completion.
So the Fricke eigenvalue is known in terms of the rank, and volley 14's formula loses its unknown sign:
  LCRoot.symbol_S_eq_fricke_gen / symbol_S_eq_series_gen   the Fricke-point formula for any level N and sign w
  LCRoot.LC_L1_series_rank     every elliptic curve over Q, N its modular level, r its rank:
                                   f | W_N = -(-1)^r f
                                   L(E,1) = (1 + (-1)^r) * sum_{d >= 1} (a_d / d) * exp(-2 pi d / sqrt N)
usage: python -u LC/mk_spec58.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
H = "(f : ℍ → ℂ)"
FP = "(FullBSDQ.LCFricke.frickePoint N hN)"
EXPN = "Complex.exp (-(2 * (Real.pi : ℂ) * d / (Real.sqrt N : ℂ)))"
RK = "Module.finrank ℤ E.Point"

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC58 (615217b5): the Fricke-point formula for ANY level N and sign w with f | W_N = -w f. -/\n"
    "theorem symbol_S_eq_fricke_gen (f : Newform) (N : ℕ) (hN : 0 < N) (w : ℂ)\n"
    "    (hW : fricke N " + H + " = (-w) • " + H + ") :\n"
    "    symbol ModularGroup.S f = (1 + w) * ePrimitive " + H + " " + FP + " := by\n"
    "  have hgl : Global (2 : ℤ) " + H + " := Newform.global f\n"
    "  have hmove := hgl.primitive_move (pos_W hN) " + FP + "\n"
    "  rw [FullBSDQ.LCFricke.frickePoint_fixed] at hmove\n"
    "  have hsl : SlashAction.map (2 : ℤ) (W N) " + H + " = (-w) • " + H + " := hW\n"
    "  have hposQ : (0 : ℚ) < (N : ℚ) * 1 := by simpa using (Nat.cast_pos.mpr hN : (0 : ℚ) < N)\n"
    "  have hV : eConst (Vmat N) (SlashAction.map (2 : ℤ) (qsl ModularGroup.S) " + H + ") = 0 :=\n"
    "    (hgl.slash _).eConst_B hposQ 0\n"
    "  have hc : eConst (W N) " + H + " = symbol ModularGroup.S f := by\n"
    "    rw [W_eq hN, hgl.eConst_mul (pos_qsl _), hV, zero_add]\n"
    "    rfl\n"
    "  rw [hsl, map_smul, Pi.smul_apply, smul_eq_mul, hc] at hmove\n"
    "  linear_combination (-1 : ℂ) * hmove\n\n"
    "/-- LC58 (615217b5): the same as a series. -/\n"
    "theorem symbol_S_eq_series_gen (f : Newform) (N : ℕ) (hN : 0 < N) (w : ℂ)\n"
    "    (hW : fricke N " + H + " = (-w) • " + H + ") :\n"
    "    symbol ModularGroup.S f = (1 + w) * ∑' d : ℕ, f.a d / d * " + EXPN + " := by\n"
    "  have he : ∀ d : ℕ, 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.sqrt N : ℂ)) * d =\n"
    "      -(2 * (Real.pi : ℂ) * d / (Real.sqrt N : ℂ)) := by\n"
    "    intro d\n"
    "    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.sqrt N : ℂ)) * d =\n"
    "        (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * d / (Real.sqrt N : ℂ)) by ring,\n"
    "      Complex.I_mul_I]\n"
    "    ring\n"
    "  rw [symbol_S_eq_fricke_gen f N hN w hW, ← Newform.eichler_eq]\n"
    "  simp only [Newform.eichler, FullBSDQ.LCFricke.frickePoint_coe, he]\n\n"
    "/-- LC58 (615217b5): THE FRICKE SIGN IS (-1)^rank, and L(E,1) with no unknown sign. For every elliptic curve\n"
    "over ℚ with modular level N, newform f and rank r:  f | W_N = -(-1)^r f  and\n"
    "L(E,1) = (1 + (-1)^r) * Σ_{d ≥ 1} (a_d / d) * exp(-2π d / √N). -/\n"
    "theorem LC_L1_series_rank (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      fricke N " + H + " = (-((-1 : ℂ) ^ " + RK + ")) • " + H + " ∧\n"
    "      LD 1 = (1 + (-1 : ℂ) ^ " + RK + ") *\n"
    "        ∑' d : ℕ, (E.LFunction d : ℂ) / d * " + EXPN + " := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E\n"
    "  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance\n"
    "  haveI : NeZero N := ⟨hn.pos.ne'⟩\n"
    "  obtain ⟨F, hs, he⟩ := hn.cusp\n"
    "  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by\n"
    "    rcases he with he | he\n"
    "    · exact ⟨-1, by norm_num, by simpa using he⟩\n"
    "    · exact ⟨1, one_ne_zero, by simpa using he⟩\n"
    "  have hLp := FullBSDQ.Formalizer.PeriodLink.L_eq_plain E A hp F hs hw hfe LD hLD\n"
    "  obtain ⟨hd, hFE⟩ := Cadence.fe hw hfe\n"
    "  have hΛL : ∀ s : ℂ, 0 < s.re → Cadence.completed F s =\n"
    "      (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * LD s := by\n"
    "    intro s hs0\n"
    "    rw [Cadence.plain_complete hs0, Cadence.scale_eq, hLp]\n"
    "  have hpar := FullBSDQ.LC_root_number_parity E LD (Cadence.completed F) hLD N hn.pos hΛL w hFE\n"
    "  have hFf : (F : ℍ → ℂ) = " + H + " :=\n"
    "    funext (FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa)\n"
    "  have hW : fricke N " + H + " = (-w) • " + H + " := by\n"
    "    rw [← hFf]\n"
    "    exact hfe\n"
    "  have hL1 : LD 1 = symbol ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link E f hfa LD hLD\n"
    "  refine ⟨N, f, hn.pos, hfa, hf1, by rw [← hpar]; exact hW, ?_⟩\n"
    "  rw [hL1, symbol_S_eq_series_gen f N hn.pos w hW, hpar]\n"
    "  congr 1\n"
    "  exact tsum_congr (fun d => by rw [hfa d])\n\n"
    "#print axioms LC_L1_series_rank\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC58a (cowboy ride volley 15; fire with: bash LC/lc_fire.sh --priv LC58a_fullBSD_Q.lean): the "
                   "Fricke sign of the curve's newform is -(-1)^rank, and L(E,1) = (1 + (-1)^rank) * sum (a_d/d) "
                   "exp(-2 pi d / sqrt N).",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC58a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
