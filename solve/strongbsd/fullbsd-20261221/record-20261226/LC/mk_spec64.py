"""mk_spec64.py - LC64a spec (cowboy ride, volley 21): ONE LEVEL, ONE SIGN.

Base LC63a. Volleys 14-20 spoke of "the modular level N" (the library's atlas level); volleys 2-13 used the newform's
own level field. Adds:
  LCLevel1 block               a newform is a Fricke eigenfunction at one level only, or it vanishes on the imaginary
                               axis (LC/LCLevel1.lean, kernel-clean alone)
  LCRoot.atlas_level_eq        for the curve's modular form at any atlas level N with f | W_N = -w f:
                                   N = f.level,   f.w = w,   w = (-1)^rank
                               (a curve's form cannot vanish on the axis: its rank-th log-moment is nonzero)
  LCRoot.LC_fricke_sign_and_series   every elliptic curve over Q, f its newform, r its rank:
                                   f.w = (-1)^r
                                   L(E,1) = (1 + (-1)^r) * sum_{d>=1} (a_d/d) * exp(-2 pi d / sqrt(f.level))
usage: python -u LC/mk_spec64.py [--force]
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
G = "(N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s"
H = "(f : ℍ → ℂ)"
RK = "Module.finrank ℤ E.Point"
THEORIES = (
    "  haveI : GaloisTheory := GaloisTheory.assembled\n"
    "  haveI : FrickeTheory :=\n"
    "    @FrickeTheory.assemblyStep (@" + T + "MixedTate.Elliptic.QGalois.assembled) (@Weight.Theory.assembled)\n"
    "  have hbar : f.bar = f := GaloisTheory.a_injective\n"
    "    (funext fun n => by rw [Newform.bar_a, hfa n]; simp)\n")

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC64 (615217b5): the atlas level is the newform's level, and the Fricke signs agree with (-1)^rank. -/\n"
    "theorem atlas_level_eq (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) (A : Atlas)\n"
    "    (hp : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)\n"
    "    {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) (hs : Score F A.tune) {w : ℂ} (hw : w ≠ 0)\n"
    "    (hfe : fricke N F = -w • (F : ℍ → ℂ)) (f : Newform) (hfa : ∀ n, f.a n = (E.LFunction n : ℂ)) :\n"
    "    N = f.level ∧ f.w = w ∧ w = (-1 : ℂ) ^ " + RK + " := by\n"
    "  have hNpos : 0 < N := NeZero.pos N\n"
    "  have hd : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)\n"
    "  have hLp := FullBSDQ.Formalizer.PeriodLink.L_eq_plain E A hp F hs hw hfe LD hLD\n"
    "  obtain ⟨hdΛ, hFE⟩ := Cadence.fe hw hfe\n"
    "  have hΛL : ∀ s : ℂ, 0 < s.re → Cadence.completed F s = " + G + " * LD s := by\n"
    "    intro s hs0\n"
    "    rw [Cadence.plain_complete hs0, Cadence.scale_eq, hLp]\n"
    "  have hpar := FullBSDQ.LC_root_number_parity E LD (Cadence.completed F) hLD N hNpos hΛL w hFE\n"
    "  have hFz := FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa\n"
    "  have hFf : (F : ℍ → ℂ) = " + H + " := funext hFz\n"
    "  have hW : fricke N " + H + " = (-w) • " + H + " := by\n"
    "    rw [← hFf]\n"
    "    exact hfe\n"
    + THEORIES +
    "  have hWM : fricke f.level " + H + " = (-f.w) • " + H + " := by\n"
    "    have h := FrickeTheory.scalar f\n"
    "    rw [hbar] at h\n"
    "    exact h\n"
    "  have hwN : ‖-w‖ = 1 := by\n"
    "    rw [hpar]\n"
    "    simp\n"
    "  have hwM : ‖-f.w‖ = 1 := by\n"
    "    rcases FullBSDQ.LCFricke.w_eq_one_or_neg_one f hbar with h | h <;> rw [h] <;> simp\n"
    "  have hlev : N = f.level := by\n"
    "    by_contra hne\n"
    "    have hz := FullBSDQ.LCLevel.f_axis_zero_of_two_levels f N f.level hNpos f.positive (-w) (-f.w)\n"
    "      hwN hwM hW hWM hne\n"
    "    obtain ⟨-, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "    obtain ⟨a, ha, -⟩ := hrank LD hLD\n"
    "    have hLan : AnalyticAt ℂ LD 1 := hLD.1.analyticAt 1\n"
    "    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'\n"
    "    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=\n"
    "      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)\n"
    "    set Gf : ℂ → ℂ := fun s => " + G + " with hGf\n"
    "    have hGdiff : DifferentiableOn ℂ Gf {s : ℂ | 0 < s.re} := fun s hs0 =>\n"
    "      (((DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl hN0)).mul\n"
    "        (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl h2pi))).mul\n"
    "          (Complex.differentiableAt_Gamma s (fun m hm => by\n"
    "            have h : 0 < s.re := hs0\n"
    "            have h2 : s.re = -(m : ℝ) := by rw [hm]; simp\n"
    "            have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m\n"
    "            linarith))).differentiableWithinAt\n"
    "    have hopen : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=\n"
    "      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)\n"
    "    have hGan : AnalyticAt ℂ Gf 1 := hGdiff.analyticAt hopen\n"
    "    have hG1 : Gf 1 ≠ 0 := by\n"
    "      simp only [hGf]\n"
    "      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_\n"
    "      · rw [Complex.cpow_def_of_ne_zero hN0]; exact Complex.exp_ne_zero _\n"
    "      · rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _\n"
    "      · rw [Complex.Gamma_one]; exact one_ne_zero\n"
    "    have hre : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re := hopen\n"
    "    have hev : Cadence.completed F =ᶠ[𝓝 1] (Gf * LD) := by\n"
    "      filter_upwards [hre] with s hs0\n"
    "      exact hΛL s hs0\n"
    "    have hΛan : AnalyticAt ℂ (Cadence.completed F) 1 := hdΛ.analyticAt 1\n"
    "    have hordA : analyticOrderAt (Cadence.completed F) 1 = (a : ℕ∞) := by\n"
    "      rw [analyticOrderAt_congr hev, analyticOrderAt_mul hGan hLan,\n"
    "        hGan.analyticOrderAt_eq_zero.mpr hG1, zero_add, ha]\n"
    "    have hne0 : iteratedDeriv a (Cadence.completed F) 1 ≠ 0 := by\n"
    "      first\n"
    "        | exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛan).mp hordA).2\n"
    "        | exact (hΛan.analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero.mp hordA).2\n"
    "    apply hne0\n"
    "    rw [completed_iteratedDeriv F hw hfe a]\n"
    "    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)\n"
    "    have hx0 : (0 : ℝ) < x := hx\n"
    "    have hax : Cadence.ray (√N) x = FullBSDQ.LCLevel.ax (x / √N) := rfl\n"
    "    rw [hFz, hax, hz _ (div_pos hx0 hd), mul_zero]\n"
    "  refine ⟨hlev, ?_, hpar⟩\n"
    "  rw [hlev] at hW\n"
    "  have hsm : (-w) • " + H + " = (-f.w) • " + H + " := hW.symm.trans hWM\n"
    "  have hneg : -w = -f.w := smul_left_injective ℂ f.ne_zero hsm\n"
    "  linear_combination hneg\n\n"
    "/-- LC64 (615217b5): ONE LEVEL, ONE SIGN. For every elliptic curve over ℚ with newform f and rank r:\n"
    "the newform's own Fricke sign is f.w = (-1)^r, and\n"
    "L(E,1) = (1 + (-1)^r) * Σ_{d ≥ 1} (a_d / d) * exp(-2π d / √(f.level)). -/\n"
    "theorem LC_fricke_sign_and_series (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ f : Newform, (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      f.w = (-1 : ℂ) ^ " + RK + " ∧\n"
    "      LD 1 = (1 + (-1 : ℂ) ^ " + RK + ") *\n"
    "        ∑' d : ℕ, (E.LFunction d : ℂ) / d *\n"
    "          Complex.exp (-(2 * (Real.pi : ℂ) * d / (Real.sqrt f.level : ℂ))) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E\n"
    "  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance\n"
    "  haveI : NeZero N := ⟨hn.pos.ne'⟩\n"
    "  obtain ⟨F, hs, he⟩ := hn.cusp\n"
    "  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by\n"
    "    rcases he with he | he\n"
    "    · exact ⟨-1, by norm_num, by simpa using he⟩\n"
    "    · exact ⟨1, one_ne_zero, by simpa using he⟩\n"
    "  obtain ⟨-, hfw, hpar⟩ := atlas_level_eq E LD hLD A hp F hs hw hfe f hfa\n"
    "  have hsign : f.w = (-1 : ℂ) ^ " + RK + " := hfw.trans hpar\n"
    + THEORIES +
    "  have hL1 : LD 1 = symbol ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link E f hfa LD hLD\n"
    "  refine ⟨f, hfa, hf1, hsign, ?_⟩\n"
    "  rw [hL1, FullBSDQ.LCFricke.symbol_S_eq_series f hbar, hsign]\n"
    "  congr 1\n"
    "  exact tsum_congr (fun d => by rw [hfa d])\n\n"
    "#print axioms atlas_level_eq\n"
    "#print axioms LC_fricke_sign_and_series\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    lev = io.open(os.path.join(HERE, "LCLevel1.lean"), encoding="utf-8").read()
    lev = "".join(l for l in lev.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC64a (cowboy ride volley 21; fire with: bash LC/lc_fire.sh --priv LC64a_fullBSD_Q.lean): the "
                   "atlas level is the newform's level; the newform's Fricke sign is (-1)^rank; L(E,1) by the series "
                   "at the newform's own level.",
            "edits": [{"old": A0, "new": lev.strip("\n") + "\n\n" + A0}, {"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC64a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
