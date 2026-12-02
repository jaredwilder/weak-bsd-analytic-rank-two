# GPT-6 overnight radically different BSD hardwall: CM discriminant -71, class-number prime-to-3 alternative

**UTC 2026-12-02 03:02**, pinned formal repo `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
**Canonical production root** `/root/work/shared/weakbsd-solve-gpt/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252/`.
**STOP ALERT:** original E2605 `H(1)=0` and unrestricted weak BSD are **NOT** proved. This is a new arithmetic pathway with different Heegner field chosen to avoid the potentially fatal p=3 | h(-31)=3 problem for the ongoing true odd-prime Kolyvagin descent. It is not a Gross–Zagier height formula, rational Heegner trace, local Tate duality or Euler-system construction.

## Core new idea, backed by PARI diagnostic and Lean arithmetic proof

Current E2605 Heegner field is K31=Q(√-31), class number h(-31)=3, which is **divisible by p=3** used by the independent `CROSS_CLOSE_DESCENT_20261202` and our `GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221` Kummer/Hecke development. This can impede ordinary p-adic primitivity arguments. Seek a different quadratic Heegner field where ALL E2605 conductor primes split yet h(K) is prime to3. A deterministic exact arithmetic search gives **K71=Q(√-71)**, *the smallest such negative fundamental discriminant found in the candidate search*, with:
- D=-71, h(-71)=7 by classical Gauss theory / independent PARI `qfbclassno(-71)=7` (NOT a directly formalized Mathlib ideal-class group cardinality theorem yet).
- χ_D(2)=χ_D(5)=χ_D(521)=+1 (the actual E2605 conductor N=32·5²·521²), checked independently by PARI. Lean proves the 2 split via D≡1 (mod8) and the true Jacobi values at 5 and 521, so actual Heegner splitting is exact.
- The complete seven positive definite reduced forms of D=-71, all rigorously proven in Lean, are:
  `(1,1,18),(2,-1,9),(2,1,9),(3,-1,6),(3,1,6),(4,-3,5),(4,3,5)`.
- A **FULL mathematical completeness theorem** `all_reduced_discriminant_minus71_are_in_seven` derives universal a≤4, |b|≤4, c≤21 bounds from the reduced-form inequalities and exact discriminant −71. Then a finite `decide +kernel` theorem proves the **ONLY** seven reduced forms exist. No sampled finite table pretending global completeness.

## Critically: all SEVEN enormous level-N Heegner forms actually generated, exact shared orientation and SL₂ matrices

`ActualSevenLevelHeegner71.lean` proves for ALL i:Fin 7 (not individual loose numbers):

- A_i is strictly positive and **N|A_i**;
- discriminant `B_i²−4A_i C_i = −71` and gcd(A_i,B_i,C_i)=1 (genuine primitive Heegner form);
- every B_i odd, `((B_i+1)/2) mod N = 105472587` SAME local choice for all seven;
- an explicit actual integer matrix `[α β; γ δ]` with determinant +1 transforms that **conductor-level** form into one of the seven reduced forms, and all seven reduced targets are represented;
- every large identity is reconstructed by Lean kernel from literal witnesses in `CM71_conductor_candidates.json`, NOT assumed from the search script.

The seven actual forms, ordered by reduced target, are:
```
[A,B,C]                               -> reduced (a,b,c)
[434305600,   210945173,  25614375] -> (1, 1,18)
[217152800,   210945173,  51228750] -> (2,-1, 9)
[868611200,  -657666027, 124487401] -> (2, 1, 9)
[1302916800,  210945173,   8538125] -> (3,-1, 6)
[651458400,   210945173,  17076250] -> (3, 1, 6)
[651458400,  -223360427,  19145459] -> (4,-3, 5)
[1954375200, 1079556373, 149081144] -> (4, 3, 5)
```
The exact SL₂ reduction matrices `(α,β,γ,δ)` in `CM71_conductor_candidates.json` and source are fully kernel proved, including determinant +1 and equality of ALL THREE transformed quadratic form coefficients, not merely discriminant matching.

`LocalOrientation71.lean` constructs the ACTUAL quadratic algebra `CMOrder71=QuadraticAlgebra ℤ (-18) 1`, Ω²−Ω+18=0, and a TRUE ring hom `evalRoot71:CMOrder71→+*ZMod 217152800` mapping Ω↦105472587. Multiplicativity is proved using an exact conductor root calculation `r²−r+18≡0 (modN)`. Defines actual integral ideals `J_i=(A_i, Ω−(B_i+1)/2)` for ALL SEVEN and kernel proves `J_i ≤ ker(evalRoot71)` unconditionally. This certifies a SAME oriented local cyclic N-isogeny ideal kernel, not synthetic congruences.

`CM71AlternateRelease.lean` gathers every proof in ONE end-to-end `full_alternate_CM71_actual_E2605_Heegner_arithmetic_package`: conductor factorization, splitting, seven exact reduced forms and bound-completeness, seven explicit proper SL₂ embeddings, actual common ring-kernel orientation. ALL proofs compile with standard axioms only `[propext,Classical.choice,Quot.sound]`. A full pinned four-module replay `REPLAY.sh` and checksum manifest make reproducible receipts; check `REPLAY.full.log` terminal sentinel before claiming full replay pass.

## Mathematical subtlety and true next wall (NO FALSE CLAIMS)

- The **numeric** fact `trueReduced71.card=7` is a theorem for literal seven reduced integer quadratic forms. The **abstract class number** `Nat.card (ClassGroup CMOrder71)=7` is *not* proved here: formalizing classical Gauss proper-form⇔invertible ideal-class correspondence (and full ring-of-integers identification) remains a separate theorem. The 3-coprime count is rigorously proven for the seven reduced forms, but do NOT promote it to a kernel-proved class number until that bijection is formalized.
- Neither algebraicity / correct modular parametrization of the resulting **seven Heegner points**, nor a real K71 class field, Shimura reciprocity/Frobenius, Gross–Zagier height, Kolyvagin nonzero Euler-system seed or local Selmer control has been proved. A sum of seven formal complex elliptic points is NOT a rational Heegner point merely because the corresponding ideal form classes exist.
- To connect immediately to the existing true p=3 Kummer lane, replace the previous K31 source `GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238/GenuineCM31LevelTrace.lean` with the ACTUAL `Fin 7` CM71 tau_i computed from the seven big A,B,C here; apply the **already proven** generic actual E2605 p3 Hecke11/23 and infinite p≡11(mod372) point-group norms (`GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/InfiniteTrueHeegnerPointNorm.lean`). Then use actual K71 class-field reciprocity and the p=3-prime-to-h(K) advantage to attempt honest derived Selmer class nonvanishing/independence. Do NOT equate the complex point sums with Galois norms in the absence of that theorem.
- If a global GZK Euler system is mathematically available with field-dependent hypotheses, check them independently for K71. The **unrestricted all elliptic curves weak BSD** is a distinct much harder problem and remains sorry.

## Production files

```
/root/work/shared/weakbsd-solve-gpt/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252/
  Reduced71Literal.lean
  ActualSevenLevelHeegner71.lean
  LocalOrientation71.lean
  CM71AlternateRelease.lean
  REPLAY.sh
  REPLAY.full.log
  *.replay.log
  SHA256SUMS
  SHA256_CHECK.log
  CM71_conductor_candidates.json
  build_conductor_forms.py
  build_conductor_forms.log
  HANDOFF.md
```

**Actual next hard work order:** Algebraize true K71 Heegner point trace at conductor N, prove true Shimura reciprocity/Hecke Frobenius at p3 auxiliary primes, then build **nontrivial** derived Euler-system class/height-to-Selmer bound to contradict E2605 rank3 under H1≠0; only after that derive actual H1=0. No IF-assumptions hidden as unconditional proof.
