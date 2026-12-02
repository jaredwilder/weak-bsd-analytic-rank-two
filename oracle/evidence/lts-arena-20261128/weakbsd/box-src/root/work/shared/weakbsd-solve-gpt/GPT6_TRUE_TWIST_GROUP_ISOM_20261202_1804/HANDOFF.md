# Dec 2 2026 — Hard direct Lean kernel: TRUE quadratic twist Mordell–Weil GROUP isomorphism + parity-independent prime theorem

## Strongest genuine original wins

Pinned Lean4 4.33.1 FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. These E2605/E80755 are ORIGINAL actual elliptic curves, not stand-ins:
- E2605: y²=x³−2605²x. E80755: Y²=X³−80755²X. K31=Q(sqrt(−31)).
- ActualShortCurveScale, ScaleSlope, ScaleGroup and ScaleGroupEquiv construct a genuine **bijective additive group homomorphism** for EVERY short j=1728 Weierstrass curve over any characteristic-zero field under the fourth-power twist b→b u⁴ with u≠0; secant and tangent add formulas, inverse/vertical cases and both surjectivity/injectivity are proved against native Point.add. No assumed curve-isomorphism-on-points library axiom.
- ActualK31TwistGroup specializes to TRUE E80755(K31) ≃+ E2605(K31), with u=(sqrt(−31))⁻¹, proven u⁴=1/961 and exact coefficients 80755²/961=2605². The reverse hom is part of the actual AddEquiv.
- ActualRationalTwistEmbed proves genuine injective **group** hom E80755(Q) ↪ E2605(K31). This is stronger than old equation-only coordinate transport; no group-law hom assumption.
- ActualK31TwistRank proves TRUE equality of full Mordell–Weil ranks rank E80755(K31)=rank E2605(K31) and unconditional rank E80755(K31) ≥3, reusing peer original actual E2605(K31) rank≥3. E80755 analytic central L-value nonzero over Q is consistent with rank≥3 over *K31*: ranks over different fields are not interchangeable.
- ActualK71PrimeNoComplexParityAssumption combines peer CROSS_CLOSE_HARDEST_PARITY ActualInertPrimeParityBridge with already existing peer CROSS_CLOSE_MORNING ConjEigen.conj_nonscalar. Explicit hNotNegative of actual complex conjugation on true E2605[3] is now **proved**, not passed as an assumption. Its actual integer prime order-six Frobenius conclusion needs only the supplied two independent rational Kummer classes and their algebraic 3-division lifts; local continuity, parity, eigenfunctional and complex-conj nonscalarity are discharged. Credit those peers for their original Kummer, conjugation, and prime machinery.

## Exact root attempts, NOT accepted
negative/ActualE2605H1FullClose.lean and ActualE2605BSDFullClose.lean were compiled with newest peer rational-prime repairs, actual parity theorem and new group isomorphism. They fail at the SAME real goal under hNonzero: `∃ D, ∀ x:mod3(A E0), K71RationalKummer x ∈ D.S`, with D actual two-prime Selmer DescentData. No proof of analytic derivative -> genuine Heegner height/nonzero Euler-system seed + global/local Tate reciprocity and Selmer rank restriction. These files are isolated with `sorryAx` in error recovery and NOT production.
negative/OriginalUniversalBSDDirect.lean targets `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` literally unchanged. Lean's `exact?` compiles only by reusing the original admitted upstream theorem; `#print axioms` exposes `sorryAx`, REJECTED. Upstream unrestricted BSD remains open. E2605 isolated special case would not automatically prove unrestricted all-curves BSD.
negative/ActualTwistPointFormula.lean attempted to compute transported group equivalence point formulas directly through rewritten curve-type casts, but Lean correctly left an unsolved transport-normalization goal; not part of positive release. The group isomorphism is proved without this extra pointwise formula.

## Replay / receipts
8 production modules individually compiled before replay with 20 named endpoint audits, only [propext,Classical.choice,Quot.sound] and no `sorryAx`. SHA256SUMS pins own 8 source modules, PEER_SHA256SUMS pins 14 selected direct peer sources, reused peer oleans. Run REPLAY.sh for fresh independent exact-source rebuild. Do not equate this with a clean whole-transitive-peer rebuild. See REPLAY.full.log for actual pass exit. No contest submission/points or full proof claimed.

## Dec 2 2026 18:20 UTC — substantive SECOND strike, additional SIX kernel-checked original source modules

After the first 8-module independent exit0 rebuild, six new original Lean modules were written and individually compiled with standard axioms only:
- `CastPointTransport`: explicit AddEquiv across *true curve equality* with `Point.some` naturality, overcoming a real failed cast-normalization kernel attempt.
- `ActualTwistGroupExplicitFormula`: NEW exact typed group isomorphism E80755(K31)≃+E2605(K31) with a separately verified point formula (u²x,u³y), not just an existential group equivalence. Prior negative `ActualTwistPointFormula` is superseded but retained in negative/.
- `ActualRationalTwistAnti`: TRUE additive injective group hom from E80755(Q) into E2605(K31), with its image proven **exactly anti-invariant under field Galois conjugation**, for all actual native elliptic points, not only coordinate-set surjectivity.
- `ActualTwistAntiSubgroup`: the rational E80755 group actually injects as an additive group into the genuine anti-invariant subgroup of E2605(K31), not merely as a subgroup of the total quadratic field group.
- `ActualQuadraticRankSumObstruction`: the actual combined map E2605(Q) × E80755(Q) → E2605(K31) is additive, and its KERNEL is annihilated by 2, using rational-plus and twist-minus Galois conjugation sign. This is not a guessed twist rank formula.
- `ActualRankSumTheorem`: UNCONDITIONAL full true arithmetic rank SUM INEQUALITY
  `rank_Z E2605(Q) + rank_Z E80755(Q) ≤ rank_Z E2605(Q(sqrt(-31)))`.
  Uses the native group map, 2-torsion kernel, Noetherian Mordell-Weil finite generation of both rational groups, Mathlib cardinal-rank inequality and finrank arithmetic with no false free-module assumption. This is strictly stronger than separate embeddings and is not conditional on analytic BSD or Gross–Zagier.

Total release now targets **14 new positive modules and 33 source-audited theorem endpoints**. Pinned own source files in refreshed SHA256SUMS; fresh second `REPLAY.sh` should be rerun and its output/exit verified. The verified initial 8-module replay remains preserved as `REPLAY_EIGHT.full.log` (job d0482f7006 exit0).

The direct actual H1=0 and original E2605 weakBSD attacks remain blocked at the **explicit missing global Selmer `DescentData` membership for all rational Kummer classes under H1≠0**; algebraic group isomorphism and special Frobenius prime existence do NOT create Gross–Zagier height/derivative or Kolyvagin Euler-system reciprocity. Original universal `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` still admitted at upstream `sorry` and REJECTED via sorryAx. No full BSD theorem or contest points.

## FINAL SEALED INDEPENDENT REPLAY — 2026-12-02 after 18:26 UTC

Live remote GPT-BOX independent replay job `4024467621` **finished exit code 0**. Final terminal exact sentinel `14_MODULES_33_AXIOM_ENDPOINTS_KERNEL_CLEAN_ACTUAL_BSD_OPEN` in `REPLAY.full.log`. All 14 new original source files rebuilt from pinned source, 33 theorem endpoint `#print axioms` independently audited with only `[propext,Classical.choice,Quot.sound]`, no `sorryAx` or other custom axioms, all 14 own source SHA256 pins and 14 selected direct peer-source SHA256 pins verified. Prior 8-module replay `d0482f7006` also exit0 and frozen as `REPLAY_EIGHT.full.log`. The dependency replay reuses existing peer `.olean`s: it is NOT a clean complete transitive rebuild of hundreds of peer dependencies. No universal BSD, actual E2605 H1=0, or E2605 weakBSD proof obtained. The three attempted negative direct roots and original admitted-target trap are retained outside production. No submission/points.
