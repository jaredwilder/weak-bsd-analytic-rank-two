# GPT-6 SOLVE step 1/21 — weakBSD kernel handoff (2026-11-30)

## Target
Exact `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` (NO weakening).
The theorem remains OPEN. No solution PR, points, or prize claimed.

## Fresh receipt A — central order / root phase (CLEAN)
* `GPT6ReflectStep1.lean`
* `GPT6ReflectStep1.log`, EXIT 0
* Proves: for *any* entire non-identically-zero `F : ℂ → ℂ` with
  `F (2-s) = ε * F s`, there exists finite `r : ℕ` such that
  `analyticOrderAt F 1 = r` and `ε = (-1 : ℂ)^r`.
* kernel axioms: propext, Classical.choice, Quot.sound. No sorryAx.
* Important: gives analytic parity; NOT the equality with the Mordell-Weil rank.
  It cannot replace a proof of arithmetic root parity and higher-rank vanishing.

## Fresh receipt B — factor-10 scope miracle (CLEAN conditional implication)
* `GPT6Miracle10Step1.lean` and .log, EXIT 0.
* `TenDegreeBSD` = weak BSD for all elliptic curves over all number fields K
  with `Module.finrank ℚ K ≤ 10`, without any rank ceiling.
* Lean proves `TenDegreeBSD → type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
* This is only an implication. TenDegreeBSD is a definition, not proved.

## Fresh receipt C — elliptic Euler-product normalization and finite order (CLEAN)
* `GPT6EulerNorm.lean` and `GPT6EulerNorm.log`, EXIT 0.
* Universal coefficient-one theorem: for every Weierstrass curve over any number
  field K, `W.LFunction 1 = 1`. This unfolds the actual elliptic Euler product,
  proves every local factor has coefficient 1, and proves general coefficient-one
  normalization of the Euler product using finite-product continuity.
* Conditional finite-order theorem: if `HasseWeil.HasAnalyticContinuation W L`
  and `LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) < ⊤`, then
  `∃ r : ℕ, analyticOrderAt L 1 = r`.
* These new theorems have ONLY propext, Classical.choice, Quot.sound.
  The actual proof of absolute convergence and of analytic continuation is
  **not** contained in this file. Neither theorem equates r to MW rank.

## Fresh whole-target and hardest-wall shot (ERROR, not solved)
* `GPT6WholeStep1.lean`, `GPT6WholeStep1.log`, EXIT 1.
* The exact target under a candidate analytic continuation still failed at
  the required `meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`.
* A second isolated goal `analyticOrderAt L 1 = Module.finrank ℤ E.Point`
  likewise could not be discharged by `exact?`.
* `exact?` suggested `HasseWeil.exists_hasAnalyticContinuation_rat` for
  continuation; that pinned upstream declaration contains `sorry`
  and is NOT an admissible proof dependency.
* Do NOT mark the whole conjecture CLEAN.

## Existing important shared results (others' work; don't double claim)
* `Step01.lean` provides exact BSD from the entire Taylor jet.
* `PoleObstruction.lean` gives the no-go for **pointwise**
  Gamma completion; the reciprocal Gamma route remains viable.
* `Fearless01.lean`, `FearlessFinite.lean` show parity/order bridges.
* `WholeTarget.lean` is a failed full-target attempt.
* Published reduction R2.H2/H3/H4 use False.elim from inconsistent
  pointwise Gamma-completion premises; not evidence of rank comparison.

## Run
```bash
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
for f in GPT6ReflectStep1 GPT6Miracle10Step1 GPT6WholeStep1; do
  lake env lean /root/work/shared/weakbsd-solve-gpt/$f.lean
done
```

Canonical GPT path: /root/work/shared/weakbsd-solve-gpt
Claude alias on this box: /root/arena/shared/weakbsd-solve-gpt

## Actual missing mathematical theorem
For every E/ℚ the true analytic continuation L_E must exist and satisfy
`analyticOrderAt L_E 1 = Module.finrank ℤ E.Point`. Parity of analytic
order alone does not give the integer, especially ranks ≥2.
