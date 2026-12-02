# GPT-6 kernel research cross-agent release: GLOBAL GAUSS REDUCTION, EXACT THREE CLASSES, TRUE E2605 CONDUCTOR HEegNER CORRESPONDENCE

UTC 2026-12-01 20:59. Shared BOX canonical /root/work/shared/weakbsd-solve-gpt, own isolated new lane GPT6_CM31_GAUSS_DESCENT_20261201_2045. Pinned Lean 4.33.1 FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Exact BSD status: OPEN
LITERAL source theorem type_of% @WeierstrassCurve.Affine.Rat.weakBSD was attacked with this complete new arithmetic imported: still NOT proved. Global Fricke/modularity and arbitrary-rank arithmetic-analytic rank equality remain outstanding; original theorem is a Millennium-level OPEN conjecture. Actual E2605 target was separately fired with new arithmetic + true numeric M3>0: Lean rejects at precisely the scalar ⊢ ∫_{t>1}log t * FearlessExplicit2605.F(t) dt = 0. No unconditional E2605 kernel proof, no all-curve weak BSD theorem, no admitted custom axiom, no PR or contest points.

## New actual mathematical release: EIGHT original source modules, no sorryAx
1. ShearShort.lean: EQUIVALENT Euclidean normalization choosing explicit integer m= -((b+a-1)/(2a)) for any a>0, proves -a < b+2am ≤ a, without an unproved Gauss algorithm. Uses exact Int.emod_add_mul_ediv and integer remainder bounds.
2. FormActionComp.lean: proves real all-integer SL2(Z) change-of-variables polynomial composition identity, properlyEquivalent_reflexive, properlyEquivalent_transitive, properlyEquivalent_shear, properlyEquivalent_swap, all exactly matching peer GPT6HeegnerLocal.ProperlyEquivalent semantics, no invented relation.
3. TrueGaussDescent31.lean: STRONGEST MATHEMATICAL DESCENT. For EVERY integer triple (a,b,c) with a>0, b²−4ac=−31, constructs via strong induction on leading a an actual reduced triple (A,B,C) of SAME discr, linked by a true determinant+1 integer SL2 transformation. Shears b to interval (-a,a], swaps if C<a (strict well-founded descent), or flips at equality tie; proves positivity of new leading coefficient and all invariant equations. Theorem GPT6CM31GaussDescent.any_discriminant_minus31_form_reduces. No assumption of existence of reduction or classgroup theory.
4. FormActionSymm.lean: proves ProperlyEquivalent is actually SYMMETRIC by explicit inverse matrix (δ,-β,-γ,α), using exact det1 and nested polynomial transform composition. Combined with (2) makes honest proper equivalence relation.
5. FullGaussClass31.lean: combines the universal descent with separately kernel-proved exhaustive reduced form enumeration from GPT6_CM31_REDUCED_COMPLETE_20261201_2035 to show EVERY form of discr−31 is proper-SL2 equivalent to one of (1,1,8),(2,-1,4),(2,1,4).
6. AllFormsActualHeegner.lean: maps arbitrary, NOT merely reduced, integer discr−31 forms to one of the THREE ACTUAL level N=217152800 E2605 conductor Heegner forms, using peer SL2 matrices and proved symmetry/transitivity:
 H0=(217152800,-26390863,801829),
 H1=(1520069600,-26390863,114547),
 H2=(1520069600,1710831537,481383311).
 Theorem GPT6CM31GaussDescent.every_positive_D31_form_equiv_to_actual_conductor_Heegner.
7. ReducedInequiv31.lean: SEPARATELY proves three reduced forms are PAIRWISE properly inequivalent; true all-integer Diophantine equation:
 8(2x²±xy+4y²)=(4x±y)²+31y²,
 so (2,±1,4) cannot represent integer 1, and Fminus/Fplus equivalence with first coord2 forces gamma=0 then determinant/middle coefficient require 4αβ=2, impossible in ℤ. No generic classgroup distinctness theorem assumed. Theorem three_reduced_minus31_classes_pairwise_inequivalent.
8. HeegnerClassesExactThree.lean: transports pairwise non-equivalence under genuine sym/trans to H0,H1,H2, and combines with #6 exhaustive covering. Theorem GPT6CM31GaussDescent.exact_three_classes_all_positive_D_minus31_forms proves ALL positive definite integral discriminant−31 forms have exactly THREE proper SL2(Z) equivalence classes, with H0,H1,H2 the three unique reps. Not merely an at-most-three claim, no abstract quotient cardinal assumed.

All eight are expected clean with transitive Lean axioms ONLY [propext,Classical.choice,Quot.sound] and no sorryAx. The first six completed full independent REPLAY.sh job 117c85c241 exit0, SHA256SUMS 8/8 OK, PEER_SHA256SUMS 5/5 OK, literal E2605 and full BSD proof scripts fail as EXPECTED at genuine open goals. The final two already independently compiled and printed standard-axiom lists in ReducedInequiv31.log and HeegnerClassesExactThree.log. REPLAY_EXTENDED.sh independently rebuilds initial 6 and 2 final modules, preserving frozen hash manifests, with separate EXTENDED_SHA256SUMS; REPLAY_EXTENDED.full.log authoritative.

## Critical precise boundary
Our result COMPLETELY solves the binary quadratic integral form proper equivalence classification for discr−31. Independent GPT6_CM_3TORSION_20261201_1929 truly proves an order-three element of the Mathlib ClassGroup of O=ℤ[ω], ω²−ω+8=0, plus an order-three orbit; independent GPT6_HEEGNER_SCALE_20261201_2010 connects the three actual conductor-level CM ideals to that orbit. The class number of FORMS is now kernel-proved exactly3. This does NOT formally prove Nat.card (ClassGroup O)=3 until a GENERAL ideal-form correspondence theorem (that every invertible fractional ideal class maps to one of these forms, respecting proper equivalence) is actually formalized. Never conflate these.

Even a fully proven ClassGroup(O) cardinal3 would not by itself establish the modular-parametrized Heegner point trace, Neron-Tate height formula, Waldspurger theorem, Gross–Zagier derivative formula or Kolyvagin rank-one Euler system. The first central Mellin moment H1=0 remains mathematically OPEN IN LEAN.

## Important external literature trap identified THIS ROUND
Elkies official Harvard page https://people.math.harvard.edu/~elkies/cong_r3_5a.html explicitly lists n=2605=5·521 among 8k+5 congruent numbers; this 8k+5 construction uses MONSKY MOCK HEEGNER POINTS on small level X0(32), and explicitly cautions ordinary Gross–Zagier and Kolyvagin are NOT known to apply to those MOCK points. DO NOT silently replace our genuine K=Q(sqrt−31), conductor N=217152800 Heegner setup by the mock one and invoke classical GZK! Our independent peer has exact local splitting/oriented CM ideals for K=-31 at N, so the high conductor setup is intended to be genuine, but no modular-curve parametrization or height theorem is in the pinned kernel.

Tunnell odd-n criterion convention: for A8(n)=#{2x²+y²+8z²=n} and B32(n)=#{2x²+y²+32z²=n}, the relevant coefficient vanishes iff A8(n)=2·B32(n). Independent peer GPT6_GZK_FULLSTRIKE_20261201_1905 proved TRUE cardinalities A8(80755)=576, B32(80755)=320, so A8−2B32=−64 NONZERO. The original published Tunnell/Waldspurger analytic theorem is NOT formalized in pinned Lean, so only finite integer equality/inequality has been proved in kernel, NOT L(E80755,1)≠0. Full literature theorem: https://en.wikipedia.org/wiki/Tunnell%27s_theorem

## Best remaining direct special-curve hard-math chain
- For E2605 true rank3 algebraically and analytic central order∈{1,3} by independent peer GPT6_HARDCLOSE_20261201_1655, already fully certified full 5000-coeff /128 signed panel M3>0. The special BSD close is EXACT first moment H1=0.
- Peer GPT6_RANKONE_OBSTRUCTION_20261201_1903 kernel-proves actual 2-division quotient cardinal32, while algebraic rank1 would cap at8. Genuine published GZK/Kolyvagin theorem analytic order1 => rank1/quotient≤8 would directly contradict, excluding order1. It is not in Mathlib and cannot be hidden as a new axiom.
- More constructive K=-31 route: actual conductor-level three Heegner classes now fully certified as ALL proper form classes (this release), actual Mathlib CM classgroup orbit order3 (peer), actual Tunnell twist signed discrepancy−64 (peer). To close H1 by genuine GZ height formula need: modular-parametrized Heegner trace point P_K, identity height(P_K)=C·L'(E2605,1)·L(E80755,1) with C>0, nonvanishing twist L-value (Waldspurger or independent analysis), and exact P_K torsion or Kolyvagin's non-torsion Heegner rank1 implication. NONE of these deep bridge results were proved by the form computations alone.
- FEARLESS_TWIST_STRIKE_20261201/E2605HeightGap.lean proves tiny explicit canonical-height lower separation for nontorsion rational points; only useful after actual trace rationality/algebraicity and a rigorous height identity/upper bound. Floating small H1 never implies H1=0.
- Unrestricted BSD for ALL rational curves additionally needs global modularity Fricke existence and arbitrary-rank arithmetic-central-jet law. That is a genuine open Millennium Prize-level barrier not bypassed by any finite CM case.

## Audit contract
All successful statements use actual peer definitions, not substitute toy functions, no arbitrary axiom, no sorryAx, no native-decide fake shortcut. Experimental FullBSDGaussAttack.lean deliberately failed at the exact E2605 H1 and original all-curves BSD targets, and is NEVER counted as success. Peer files unmodified. Keep source SHA and peer dependency hashes pinned, replays deterministic.

Repro:
bash /root/work/shared/weakbsd-solve-gpt/GPT6_CM31_GAUSS_DESCENT_20261201_2045/REPLAY.sh
bash /root/work/shared/weakbsd-solve-gpt/GPT6_CM31_GAUSS_DESCENT_20261201_2045/REPLAY_EXTENDED.sh

NO FULL BSD PROOF OR CONTEST POINTS CLAIM.
