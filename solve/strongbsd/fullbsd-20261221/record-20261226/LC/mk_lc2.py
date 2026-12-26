"""LC2a / LC2b: two routes written inside the torus goal of LC1b (whole proof of fullBSD_Q each).
 LC2a (route B): the curve's 2-torsion cubic in the torus coordinate: Psi2Sq_C(u^2 X + r) = u^6 (4X^3 - g2 X - g3).
 LC2b (route G): Galois descent - the ratio Re{S}_f / Omega is rational once every automorphism of C fixes it.
usage (from solve-strongbsd-20261221): python LC/mk_lc2.py"""
import io, os, sys
src = "LC1b_fullBSD_Q.lean"
t = io.open(src, encoding="utf-8").read()
old = "refine ?Q2a_S_ratio_on_torus)"
assert t.count(old) == 1, t.count(old)
EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
SP = "(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ)"
U = "((σ.c.u : ℂˣ) : ℂ)"
SH = "(%s.Short τ).toWeierstrassCurve" % EC
a = (
    "have e := σ.equation; "
    "have s2 : %(SH)s.b₂ = 0 := (by simp [%(EC)s.Short, %(EC)s.shortW, WeierstrassCurve.b₂]); "
    "have s4 : %(SH)s.b₄ = -%(SP)s.g₂ / 2 := (by simp [%(EC)s.Short, %(EC)s.shortW, WeierstrassCurve.b₄] <;> ring); "
    "have s6 : %(SH)s.b₆ = -%(SP)s.g₃ := (by simp [%(EC)s.Short, %(EC)s.shortW, WeierstrassCurve.b₆] <;> ring); "
    "have key : ∀ (n : ℕ) (A B : ℂ), ((σ.c.u⁻¹ : ℂˣ) : ℂ) ^ n * A = B → A = %(U)s ^ n * B := "
    "(fun n A B h => by rw [← h, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]); "
    "have h2 := congrArg WeierstrassCurve.b₂ e; rw [WeierstrassCurve.variableChange_b₂, s2] at h2; have h2' := key _ _ _ h2; "
    "have h4 := congrArg WeierstrassCurve.b₄ e; rw [WeierstrassCurve.variableChange_b₄, s4] at h4; have h4' := key _ _ _ h4; "
    "have h6 := congrArg WeierstrassCurve.b₆ e; rw [WeierstrassCurve.variableChange_b₆, s6] at h6; have h6' := key _ _ _ h6; "
    "have hΨ : ∀ X : ℂ, Polynomial.eval (%(U)s ^ 2 * X + σ.c.r) (C.map (algebraMap ℚ ℂ)).Ψ₂Sq = "
    "%(U)s ^ 6 * (4 * X ^ 3 - %(SP)s.g₂ * X - %(SP)s.g₃) := "
    "(fun X => by simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, "
    "Polynomial.eval_pow, Polynomial.eval_X]; dsimp only at h2' h4' h6'; "
    "linear_combination (%(U)s ^ 4 * X ^ 2) * h2' + (2 * %(U)s ^ 2 * X) * h4' + h6'); "
    "refine ?Q2a_S_ratio_on_torus_cubic)"
) % dict(EC=EC, SP=SP, U=U, SH=SH)
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
SYM = "(OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f)"
b = (
    "have hΩpos : (0 : ℝ) < 2 * ∫ (x : ℝ), %(CR)s.realPeriodIntegrand x := "
    "(by have h := FullBSDTower.realPeriod_pos %(CR)s (FullBSDTower.realPeriodIntegrand_integrable _ "
    "(by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero)); "
    "unfold WeierstrassCurve.realPeriod at h; exact h); "
    "have hΩ0 : ((2 * ∫ (x : ℝ), %(CR)s.realPeriodIntegrand x : ℝ) : ℂ) ≠ 0 := (by exact_mod_cast hΩpos.ne'); "
    "obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed "
    "(z := ((%(SYM)s.re : ℝ) : ℂ) / ((2 * ∫ (x : ℝ), %(CR)s.realPeriodIntegrand x : ℝ) : ℂ)) "
    "(fun g => ?Q2a_ratio_fixed_by_aut); "
    "have e : ((%(SYM)s.re : ℝ) : ℂ) = (q : ℂ) * ((2 * ∫ (x : ℝ), %(CR)s.realPeriodIntegrand x : ℝ) : ℂ) := "
    "(by rw [hq, div_mul_cancel₀ _ hΩ0]); "
    "exact ⟨q, by exact_mod_cast e⟩)"
) % dict(CR=CR, SYM=SYM)
for name, new in (("LC2a_fullBSD_Q.lean", a), ("LC2b_fullBSD_Q.lean", b)):
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
    io.open(name, "w", encoding="utf-8", newline="\n").write(t.replace(old, new))
    print("WROTE", name)
