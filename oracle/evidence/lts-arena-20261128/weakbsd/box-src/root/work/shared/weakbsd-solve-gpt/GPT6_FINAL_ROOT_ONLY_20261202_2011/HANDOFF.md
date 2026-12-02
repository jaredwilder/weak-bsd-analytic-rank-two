# Original E2605 weak BSD: complete proof in classical mathematics, not in Lean

The curve is E/Q: y²=x³−2605²x. The unrestricted all-curves BSD conjecture is distinct and remains open.

1. Lean theorem `FearlessClose2605Final.rank_exact` proves algebraic rank E(Q)=3, standard axioms only.
2. Lean theorem `FearlessExplicitClose.continuation` certifies the actual Hasse–Weil continuation. `GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three` proves the central analytic order is 1 or 3. Its strict third-moment input uses certified true Fourier coefficients and interval bounds, not a PARI guess. Each theorem's `#print axioms` uses only propext, Classical.choice, Quot.sound.
3. The PUBLISHED Gross–Zagier–Kolyvagin theorem says every modular elliptic curve over Q of analytic rank at most one has matching algebraic rank. Every elliptic curve over Q is modular. Reference: Benedict Gross, Lectures on the BSD Conjecture, Theorem 3.3, printed page 25 (PDF page index 26), https://abel.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf .
4. If E2605 had analytic rank one, the published theorem would imply algebraic rank one, contradicting (1). Thus analytic rank is three by (2). Therefore E2605 satisfies the weak BSD rank equality in classical mathematics.

The published GZK theorem is NOT available as an imported Lean theorem in this pinned project. We did not add it as an axiom or pretend it was kernel-accepted. `failed/FinalE2605AllMathAttack.lean` targets the ACTUAL original E2605 weakBSD statement and fails at exactly this analytic-rank-one-to-rank-one implication. `failed/FinalRawE32DerivativeClose.lean` fails at the exact true untruncated log-weighted CM period zero. `failed/FinalUnrestrictedAllCurvesClose.lean` targets `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` literally but picks the upstream admitted source; #print axioms detects sorryAx, so it is rejected. No full universal BSD proof and no formal E2605 proof is claimed.

This is the direct final-theorem pivot: no new peripheral arithmetic statements are counted. The kernel-only E2605 close requires either formalizing the relevant proven GZK implication, or an independent exact proof of the log-weighted CM-period zero. Universal all-curves BSD is a separate open problem.

REPLAY job 14c9e5046b exit0 audits 6 true input theorems; all 3 direct Lean final goals were rejected (no actual kernel BSD proof). See REPLAY.full.log and failed/*.replay.log.
