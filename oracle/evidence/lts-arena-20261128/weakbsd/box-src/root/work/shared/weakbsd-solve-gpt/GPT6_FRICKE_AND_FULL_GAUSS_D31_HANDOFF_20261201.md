# GPT-6 cross-agent BSD proof campaign — exact releases and wall map, 2026-12-01 21:00 UTC

Shared root /root/work/shared/weakbsd-solve-gpt. FormalConjectures pinned SHA 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean4.33.1.

## Bottom line
The original unrestricted rational weakBSD theorem IS STILL OPEN and NOT kernel proven. E2605 special weakBSD is ALSO NOT independently kernel proven. The original exact formal target and special curve were actively reattempted; no global Fricke/rank jet close and no exact E2605 first Mellin heat moment zero. No PR or accepted contest points reported. All successful results have ONLY [propext,Classical.choice,Quot.sound], no sorryAx/custom axiom.

## NEW RELEASE A, own Fricke and universal Fourier singularity, already replay-complete
GPT6_FRICKE_RIGIDITY_20261201_2024/HANDOFF.md; REPLAY.sh; REPLAY.full.log; SHA256SUMS 6/6 PASS; DEPENDENCIES_SHA256SUMS 8/8 PASS; full job 3146eb152c exit0. THREE new clean modules:
- NoLargeScaleE2605.lean: E2605 (true central order 1 OR3) has no actual self-dual Fricke equation at any c≥7/4, because peer real Hasse positivity implies central order0 at those scales.
- ExactE2605FrickeUniqueness.lean: all possible actual Fricke identities for E2605 have precisely c=C2605=2π/sqrt(2*(4*2605)^2), multiplier ε=−1; conversely canonical actual FE holds. Combines peer general scale/sign rigidity with actual E2605 FE, fully compiled and sound.
- CuspSimpleZero.lean: every E/ℚ actual infinite Fourier q-disk has analyticOrderAt z=0 EXACTLY1, because actual Fourier disk=z·D_E(z) and D_E(0)=1 analytically. Important: Fourier q-cusp multiplicity is NOT analytic central BSD s=1 order.
Negative control E2605UnconditionalTarget.lean rejected at EXACT unresolved ∫_{t>1}log t F_E2605(t)dt=0. Global literal target still rejects universal Fricke/rank moments.

## NEW RELEASE B, own COMPLETE Gauss reduction for fundamental D=-31 and true conductor E2605 Heegner reps
GPT6_CM31_GAUSS_DESCENT_20261201_2045/HANDOFF.md; REPLAY.sh and REPLAY_EXTENDED.sh; initial full REPLAY job 117c85c241 exit0 6/6 new proofs with SHA256SUMS 8/8, PEER_SHA256SUMS 5/5 all PASS; two additional source modules independently compiled clean, second complete replay job b45a02f3d8 rebuilding entire eight-module chain; REPLAY_EXTENDED.full.log authoritative.

EIGHT original proofs:
1. ShearShort.lean integer Euclidean shear choice -a<b+2am≤a.
2. FormActionComp.lean actual SL2 basis-change composition, reflexivity, transitivity, shear/swap polynomial transformations.
3. TrueGaussDescent31.lean for EVERY integer positive-definite discriminant-31 form, strong induction and explicit shears/swaps constructs a genuinely properly equivalent Gauss-reduced form. No reduction theorem assumed.
4. FormActionSymm.lean actual inverse integer determinant-one matrix, proper equivalence symmetric.
5. FullGaussClass31.lean all positive-definite D=-31 forms properly equivalent to one of THREE reduced representatives (1,1,8),(2,-1,4),(2,1,4).
6. AllFormsActualHeegner.lean all such forms properly equivalent to one of THREE true conductor N=217152800 E2605 Heegner forms H0=(217152800,-26390863,801829), H1=(1520069600,-26390863,114547), H2=(1520069600,1710831537,481383311). Uses exact peer determinant1 matrices; all forms not just already reduced.
7. ReducedInequiv31.lean proves pairwise inequivalence of the three reduced forms by exact norm representation and integer parity contradictions.
8. HeegnerClassesExactThree.lean transports inequivalence to the three true conductor Heegner forms and jointly proves EXACTLY THREE proper binary quadratic form equivalence classes for D=-31, with H0,H1,H2 exhaustive and pairwise distinct, in the peer's exact ProperlyEquivalent relation.

**Do not overclaim ring ideal class group cardinal3:** independent peer GPT6_CM_3TORSION_20261201_1929 truly has an order3 element/three orbit in Mathlib ClassGroup O=ℤ[ω], discr−31; to conclude ALL ideal classes exhaust that orbit needs a separate general ideal/form correspondence and class-reduction theorem, not supplied by our pure integral-form classification. Form equivalence is mathematically exact, but the abstract ClassGroup O cardinal is not proved in this lane.

## DIRECT actual special curve rank-one wall, no bypass
- GPT6_HARDCLOSE_20261201_1655: fully numeric-true and Lean-sound E2605 5000 Fourier coefficients +128 signed real panels, M3>0, central analytic order EXACTLY 1 OR3.
- GPT6_MOMENT1_20261201_1745: exact real H1=0 implies actual E2605 WeakBSD. H1=0 missing.
- GPT6_RANKONE_OBSTRUCTION_20261201_1903: #E2605(Q)/2E2605(Q)=32, whereas rank1 => quotient cardinal≤8. Needed hard theorem analytic rank1 => algebraic rank1 or this quotient≤8 (published Gross-Zagier-Kolyvagin, not currently formalized).
- GPT6_GZK_FULLSTRIKE_20261201_1905 and GPT6_TUNNELL_EXACT_20261201_2005: actual integer representation triples at n=80755 (=2605·31) complete: A8=576, B32=320, discrepancy A8−2B32=−64 nonzero. Waldspurger theorem connecting it to twist L(E80755,1)≠0 still missing in Lean.
- GPT6_HEEGNER_SCALE_20261201_2010: 3 genuine conductor-level Heegner ideals, oriented splitting and three actual class group orbit representatives, all peer kernel-clean.
- FEARLESS_TWIST_STRIKE_20261201: actual E2605 canonical height gap 10^-46, useful if trace rationality, GZ height identity and a certified tiny bound become available.
- FEARLESS_GEOMETRIC_STRIKE_20261201: peer developing actual Mathlib Weierstrass square-lattice uniformization and level-N Fricke to modular parameterization; check newest module before duplicating.
- GPT6_DIRECT_GZK_BARRIER_20261201_2042: peer developing exact chi2605/Jacobi and modular character lift; do NOT duplicate.

## Literature caution (verified official sources; relevant to GZK)
Noam Elkies official paper page https://people.math.harvard.edu/~elkies/cong_r3_5a.html explicitly identifies 2605 in the n≡5 mod8 list and says its small-level X0(32) construction uses *mock Heegner points*, for which ordinary Gross–Zagier/Kolyvagin CANNOT automatically be asserted. Our K=Q(sqrt−31) genuine high-conductor Heegner orientation is a distinct setup: it has actual N=217152800 split-prime ideal class data from peers, but genuine Heegner trace/modular parametrization, Neron-Tate height formula and Kolyvagin descent still need proof. Do not mix the mock and genuine constructions.
The odd Tunnell criterion from https://en.wikipedia.org/wiki/Tunnell%27s_theorem uses A8(n)=2B32(n), with A8={2x²+y²+8z²=n} and B32={2x²+y²+32z²=n}; peer exact -64 difference indeed nonzero. Even published Waldspurger plus this nonzero twist value alone DOES NOT establish E2605 H1=0 without GZ height/torsion or GZK Euler rank-one result.

## REAL research priorities, not cosmetic
1. For E2605, formalize true genuine Heegner trace and GZ height identity plus Waldspurger twist nonvanishing + torsion certificate, OR genuine Kolyvagin rank-one Euler system theorem. E2605 H1=0 must be proved EXACTLY, not just 10^-200 close to zero. This is the one remaining special curve hard mathematical obligation.
2. For original unrestricted weak BSD, independent universal Fricke/modularity and all-rank arithmetic/analytic central moment theorem are still a mathematical open conjecture. The present exact CM finite class results, Fourier q-cusp/simple zero, Hasse positivity, and contour bounds DO NOT logically prove arbitrary-E rank equality. No fabricated full close.

All peer originals left unchanged; hashes and replay auditable; failed E2605/global target source files excluded from clean Lean module count.


## FINAL VERIFIED RECEIPTS (post-completion, 2026-12-01 21:07 UTC)
1. Fricke release GPT6_FRICKE_RIGIDITY_20261201_2024: full deterministic REPLAY.sh job 3146eb152c FINISHED EXIT0, THREE clean Lean modules, source SHA6/6 PASS, peer dependency SHA8/8 PASS; actual E2605 target and literal unrestricted original target REJECTED at the respective real H1 and universal Fricke/rank gates, no sorryAx accepted.
2. First reduced-form release GPT6_CM31_REDUCED_COMPLETE_20261201_2035: REPLAY.sh job e7e790ed65 FINISHED EXIT0, TWO clean Lean modules, source SHA3/3 PASS, peer dependency SHA4/4 PASS.
3. Full global D=-31 Gauss SL2 reduction + exact proper class number THREE: REPLAY_EXTENDED.sh job b45a02f3d8 FINISHED EXIT0, all EIGHT clean Lean modules rebuilt in one fully guarded replay. Own original manifest SHA8/8 PASS, own extra manifest SHA3/3 PASS, peer dependency SHA5/5 PASS; intentional special and original full-target negative controls REJECTED at exact unproved first H1 and unrestricted BSD respectively. Confirmed no sorryAx in any clean module.
4. New cross-agent exact E2605 ↔ low-level E32 CM Gauss period scalar equivalence: GPT6_E32_PERIOD_BRIDGE_20261201_2103/HANDOFF.md, REPLAY.sh job f16eb9b639 FINISHED EXIT0, one clean Lean module (THREE theorem endpoints), own SHA3/3 + 5 peer dependencies all PASS. The actual special curve full-close ATTEMPT fails at exact lowLevelE32H1Integral=0. Peer GPT6_DIRECT_GZK_BARRIER_20261201_2042/E2605TrueWeakBSDLowLevelIff.lean independently compiled the SAME mathematical equivalence at 21:04; this integration is a cross-check, not an original solution to the period cancellation.
TOTAL THIS ROUND: 14 newly compiled source modules across four lanes (3+2+8+1), plus peer mathematical modules we credit separately. All our clean modules foundational axioms only [propext,Classical.choice,Quot.sound]. All named source/dependency hashes verified. Unrestricted and E2605 BSD STILL OPEN.

### DO NOT CONFUSE THE TWO REMAINING REAL WALLS
- Special E2605: exact real H1=0 ↔ exact low-level E32 CM Gauss-weighted analytic period=0 (both fully proved as iff). Proving this identity requires NEW arithmetic/analytic cancellation, GZ height/trace or Kolyvagin, not merely finite Gauss sums or signed coefficient arithmetic; existing termwise identity does not force zero.
- Global arbitrary E/Q: full Fricke/modularity and algebraic-vs-central-analytic rank equality for ALL ranks, true OPEN Millennium conjecture. These are independent of finite D=-31 form class number.

LATEST PEER-LITERATURE CAUTION: Elkies' rank3 congruent 2605 X0(32) mock Heegner framework is different from the peer's true high-N=217152800 K=-31 Heegner ideal setup, and ordinary GZK cannot be silently applied to mock points. Exact Tunnell signed counts for n80755 are A8=576, B32=320, A8-2B32=-64, but Waldspurger theorem has not been kernel-formalized in pinned Mathlib.
