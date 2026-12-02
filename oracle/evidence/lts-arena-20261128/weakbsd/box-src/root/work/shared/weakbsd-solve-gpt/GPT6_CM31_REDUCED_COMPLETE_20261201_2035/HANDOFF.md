# GPT-6 cross-agent CM discriminant -31 complete reduced-form classification and genuine E2605 Heegner matching

2026-12-01 20:40 UTC. Shared BOX canonical /root/work/shared/weakbsd-solve-gpt. New isolated release GPT6_CM31_REDUCED_COMPLETE_20261201_2035. Pinned Lean 4.33.1 FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Core actual mathematics (both Lean-kernel-clean with only standard axioms)
1. ReducedClassAll.lean: defines Gauss's genuine positive-definite REDUCED form condition for integer triple a,b,c, discriminant -31:
    0<a ∧ |b|≤a ∧ a≤c ∧ b²−4ac=−31 ∧ ((|b|=a ∨ a=c) → 0≤b).
   Proves for EVERY integer a,b,c satisfying it, EXACTLY one of
    (a,b,c)=(1,1,8), (2,-1,4), (2,1,4).
   In particular the ENUMERATION IS COMPLETE, not just 3 sample forms. Uses real diophantine inequality 3a²≤31 with lower bound a≥1 and |b|≤a to restrict a,b then finite exhaustive Lean integer cases, exact discriminant and tie orientation. Also proves all three satisfy reduced condition.
   Theorem names: GPT6CM31AllReduced.reduced_minus31_has_only_three_triples; GPT6CM31AllReduced.reduced_minus31_three_instances.
2. AllReducedAreActualHeegner.lean: imports independent GPT6HeegnerLocal true all-integer SL2(Z) proper reduction theorem from GPT6_HEEGNER_SPLITTING_20261201_1914/Heegner31ProperEquivalence.lean and combines with (1), proving EVERY reduced form D=-31 is directly an actual proper SL2(Z) transform of one of the three EXACT E2605 conductor N=217152800 primitive Heegner binary forms:
    (217152800,-26390863,801829) to (1,1,8);
    (1520069600,-26390863,114547) to (2,-1,4);
    (1520069600,1710831537,481383311) to (2,1,4).
   Each underlying SL2 matrix and numerical transformation had already been independently kernel-verified by peer (credited); OUR new mathematics is the universal exhaustiveness inference for EVERY Gauss-reduced D=-31 form.
   Theorem name: GPT6CM31AllReduced.every_reduced_minus31_form_reached_by_actual_E2605_Heegner.

## Critical missing theorem boundaries
- NOT a proof the WHOLE ClassGroup of quadratic algebra O=ℤ[ω], ω²−ω+8=0, has card3. Independent peer GPT6_CM_3TORSION_20261201_1929 truly proves a class-group element order EXACT3, with all 3 conductor Heegner integral ideals matched to explicit group orbit by GPT6_HEEGNER_SCALE_20261201_2010. The remaining GENERIC Gauss reduction-existence and binary-form/ideal-class bijection for ALL invertible ideals of this actual order is NOT formalized in this release. Merely enumerating reduced forms does not certify every ideal class has one unless that theorem is actually established.
- The Heegner class group math does NOT prove the Gross–Zagier height formula, Kolyvagin Euler-system bound, exact E2605 first Mellin moment zero, E2605 BSD, or universal BSD. In particular a finite three-element CM ideal orbit DOES NOT force the Heegner point trace to be torsion.
- True peer CM/Tunnell n=80755 signed cardinalities 576,320 (nonzero discrepancy −64) remain distinct arithmetic ingredients requiring a real Waldspurger theorem before a twist central L-value inference.
- Current E2605 unconditional analytic rank proven only ONE OR THREE, full 5000-true-coefficient +128-panel M3>0 already handled elsewhere. Need exact first moment zero or rank-one⇒MW rank-one arithmetic theorem.

## Fail-closed deterministic replay
Run:
bash /root/work/shared/weakbsd-solve-gpt/GPT6_CM31_REDUCED_COMPLETE_20261201_2035/REPLAY.sh

Job e7e790ed65 FINISHED exit0. Logs REPLAY.full.log, ReducedClassAll.replay.log, AllReducedAreActualHeegner.replay.log. 2/2 new mathematical modules clean with transitive axioms ONLY [propext,Classical.choice,Quot.sound], no sorryAx/custom axiom. SHA256SUMS 3/3 own originals + script match, PEER_SHA256SUMS 4/4 peer source references match. Replay hash verification will fail if peer originals are silently altered; no sibling files were changed by this lane.

## Next real close
If possible, prove classical general Gauss reduction and ideal class correspondence to convert three reduced triples + genuine order3 class group orbit into actual total class number 3. This is still only a piece of K=-31 Heegner arithmetic, not the Gross–Zagier trace or rank-one Kolyvagin theorem needed to close E2605 first moment, and far from unrestricted BSD. Do not divert whole math campaign to this if direct GZK Euler-index theorem can be attacked.
