# GPT-6 morning original BSD hard-wall: actual discriminant -71 class group order SEVEN + true E2605 seven-point arithmetic bridge

UTC date **2026-12-02**; base `/root/work/shared/weakbsd-solve-gpt/`; source root `/root/work/shared/weakbsd-solve-gpt/GPT6_MORNING_SELMER_P3_CM71_20261202_1530/`. Pinned FormalConjectures git `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Lean4 v4.33.1.

## Non-negotiable global proof status

**No unconditional full solution:** Original theorem `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` remains an unsolved Millennium problem, and special E2605 first Mellin heat moment `FearlessExplicitClose.H 1 = 0` / the genuine raw E32 CM-period `GPT6CompositeGauss.rawE32TwistedH1=0` remain **unproved in Lean**. Direct attempts were ACTUALLY compiled in `EXPERIMENTAL/ActualFullCloseProbe.lean/.log`: all three failure/error recovery endpoints depend on `sorryAx` and are excluded from any production import. No fake points, invented GZK bridge, points earned, or PR.

## New mathematically substantive kernel proof (novel relative to previous cross-agent handoffs)

### I. An ACTUAL exact order-seven Mathlib class-group element for `O_-71`

Original quadratic order `CMOrder71 := QuadraticAlgebra ℤ (-18) 1`, with `ω=(0,1)` and `ω²−ω+18=0`; D=−71. Define **actual** integral ideal `P2=Ideal.span {(2:CMOrder71),omega71}`. This goes materially further than earlier peer `Reduced71Literal.lean` merely proving seven primitive reduced binary forms or the peer `CM71Ideal.lean` constructing a common cyclic-N conductor orientation.

`CM71PrimeSeven.lean` proves, unconditionally and with exact ring-theoretic ideals,

```
  true_CM71_prime2_seventh_power_principal :
  P2^7 = Ideal.span {omega71 + 10}
```

The proof constructs a **valid multiplicative ring hom** `eval128:CMOrder71→+*ZMod 128`, ω↦118, and the exact conductor ideal kernel `ker(eval128)=(128, ω−118)`. Because `118²−118+18 ≡ 0(mod128)` and ω↦118 is even, `(2,ω)^7` is killed mod128. The reverse principal containment uses a fully kernel-computed eight-term Bézout identity

```
  ω+10 = -4*2^7 +3*2^6 ω -4*2^5 ω² +2*2^4 ω³
          -3*2^3 ω⁴ -4*2^2 ω⁵ +0*2 ω⁶ - ω⁷.
```

Also exact `(ω+10)(11−ω)=128`. The two ideal containments give equality *without* a finite table or assuming class number seven.

`CM71NormDomain.lean` proves the actual norm `N(a+bω)=a²+ab+18b²`, multiplicativity, 4N=(2a+b)²+71b², N≠2 (no integer norm-two elements), norm detects zero, and actual integral domain instances.

`CM71PrimeClassSeven.lean` uses this norm to prove that P2 is **nonprincipal**. The kernel-certified class-group construction proves its fractional ideal is invertible because its seventh power is the nonzero principal `(ω+10)`, then derives

```
  true_CM71_prime_ideal_class_exact_order_seven :
    orderOf (primeClass71 : ClassGroup CMOrder71) = 7
```

This is the **ACTUAL Mathlib `ClassGroup` of the integral quadratic order**, not a synthetic cyclic type. `CM71ClassOrbitSeven.lean` also proves all seven powers `class(P2)^i` for i:Fin7 are pairwise distinct, its subgroup `zpowers` has cardinal exactly 7, and `class(P2)^3≠1`.

`CM71Prime2Maximal.lean` further proves P2 is a **genuine maximal prime ideal** of residue-field cardinal 2: it constructs `evalCM71Two:CMOrder71→+*ZMod2`, proves its exact kernel equals P2, proves surjectivity and maximality, and `Nat.card(CMOrder71 ⧸ P2)=2`. This rules out calling a nonprime ideal a 'prime' by name alone.

**Critical limitation:** A subgroup of order seven does NOT imply the whole `ClassGroup CMOrder71` has cardinal 7 or is free of other 3-torsion. Proving h(-71)=7 for the WHOLE class group requires an additional general form↔ideal class or Minkowski completeness theorem. Even the whole class-number theorem does not prove Heegner reciprocity, Gross–Zagier, Kolyvagin, or special BSD.

### II. Original E2605, true seven CM71 points and honest group-valued Hecke

Peer source basis: `GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252/ActualSevenLevelHeegner71.lean` kernel proves **seven real conductor-N** quadratic forms (N=217152800), their exact discriminant−71, primitivity, local cyclic N-orientation, and true SL₂ transformations. `ActualCM71HeegnerComplex.lean` constructs their actual τ_i=(-B_i+i√71)/(2A_i), proves all positive imaginary parts and actual quadratic equations (no imaginary fake reduced class proxies).

Using the already kernel-verified independent peer full genuine `E2605` qlog Hecke norm and the elliptic-point group homomorphism, `CM71TrueSevenPointNorm.lean` proves for all good Gaussian CM-inert p (and every m:ℂ) the **TRUE Mathlib E2605 elliptic point-group** identity:

```
    ∑ i:Fin7 ∑ b:ZMod p φ_m((τ_i+b)/p) +
    ∑ i:Fin7 φ_m(p*τ_i) = 0.
```

No truncated Fourier sum, no asserted rationality or normalized modular parametrization. The scale m of `φ_m` remains explicitly arbitrary. This is complex group-valued Hecke geometry, **not** a Galois ring-class-field norm relation.

### III. Infinitely many original E2605 primes simultaneously valid for K=-31 AND K=-71, with exact v3=1

`CM71GoodPrimeSelection.lean` proves via Dirichlet infinitely many real primes p≡11(mod237708) (the actual modulus includes 4,3,9,31,71) such that original E2605 has good reduction, a_p(E2605)=0, is simultaneously inert in Q(√−31) and Q(√−71), and the actual reduced elliptic curve over F_p has exactly #E(F_p)=p+1 with **3|p+1 and 9∤p+1**. The exact local 3-valuation one tightens the peer p3 selection from p≡11(mod372), where only divisibility by 3 had been proven.

`MorningCM71Release.lean` combines the ACTUAL order-seven class group, TRUE local residue prime, seven genuine conductor-N CM point-group Hecke norm, and exact-v3 local group. See `true_CM71_E2605_seven_class_Heegner_and_exact_local_p3`, `true_CM71_prime2_maximal_with_exact_order_seven`, `true_CM71_Heegner_p3_infinitely_many`.

## 9 production modules and kernel audits

1. `CM71GoodPrimeSelection.lean` (6 named axiom endpoints)
2. `ActualCM71HeegnerComplex.lean` (2)
3. `CM71TrueSevenPointNorm.lean` (2)
4. `CM71PrimeSeven.lean` (1)
5. `CM71NormDomain.lean` (4)
6. `CM71PrimeClassSeven.lean` (5)
7. `CM71ClassOrbitSeven.lean` (3)
8. `CM71Prime2Maximal.lean` (3)
9. `MorningCM71Release.lean` (3)

Total **29 named endpoint axiom audits**, all transitive axioms subsets of `[propext,Classical.choice,Quot.sound]`. Production imports contain **NO sorryAx**. Positive source files compiled individually, with `.olean` and `.log`; independent full pinned replay is `REPLAY.sh` and output `REPLAY.full.log`, terminal sentinel only when 9/9 rebuild succeeds. `SHA256SUMS`, `SHA256_CHECK.log`, `PEER_SHA256SUMS`, `PEER_SHA256_CHECK.log`, and `OVERNIGHT_SHA256_CHECK.log` pin own proof sources, selected direct peer sources, and original overnight source release. Some transitive precompiled peer `.olean`s are reused through the independently vetted `POINT_SUCCESS_LEAN_PATH` (selected direct peer source checksums are not a complete transitive source manifest). Failed original targets are preserved in `EXPERIMENTAL` but never imported.

## Exact remaining wall (DO NOT PRETEND OTHERWISE)

- **Concrete E2605 `H1=0`:** Even this genuine order-seven class and 7-point Hecke package do **NOT** yield an arithmetic point in a ring class field. Need actual correct Manin/period normalization for the modular parametrization `X0(217152800)→E2605`, prove τ_i correspond via Shimura reciprocity to algebraic Heegner points and actual Frobenius Galois actions on class field extensions, prove Gross–Zagier **actual height ↔ L'(E/K,1)** formula and construct Kolyvagin nonzero Euler classes/local Tate duality+Selmer control. Main precise existing conditional theorem `GPT6OddPrimeDivision.actual_E2605_H1_zero_of_three_Euler_descent` assumes `hsystem`: `H1≠0→∃DescentData ...`, and this is NOT provided by any current release. The actual E2605 rank-three quotient ≥27 vs rank-one Selmer size ≤3 contradiction is available *once* that descent mechanism is proved.
- **Auxiliary E80755**: numerical central value positive in exact rational Python arithmetic; check 802000-step integer certificate in trusted Lean still blocked by performance/OOM of naive `decide +kernel`. VM #eval is NOT kernel proof. Numerical nonvanishing alone is not H1(E2605)=0 or Gross–Zagier.
- **Unrestricted `type_of% @WeierstrassCurve.Affine.Rat.weakBSD`:** an open Millennium conjecture. Even proving one E2605 case would not prove it for all E/Q. Our unconditional direct checker attack failed; no fake theorem, points or PR.

## Full reproduction

```
bash /root/work/shared/weakbsd-solve-gpt/GPT6_MORNING_SELMER_P3_CM71_20261202_1530/REPLAY.sh
```

Collaborators: `GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252`, `CM71_AUTOMATION_IDEAL`, `GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221`, `GPT6_KERNEL_WALL_STRIKE_20261202_0221`, `CROSS_CLOSE_DESCENT_20261202`, `GPT62_NIGHT_NULLSTELLENSATZ_20261202`, `GPT6_OVERNIGHT_HARDCLOSE_20261202_0127`, and all earlier linked CM and elliptic group projects. New source authorship confined to this release; all reuse credited and dependency hashes published. No IOUs or fabricated full closure.

## Independently corroborated contemporaneous cross-agent close (later same UTC morning)

Independent peer `/root/work/shared/weakbsd-solve-gpt/GPT6_MORNING_TRUE_CM71_CLASS7_20261202_1534/` simultaneously constructed the **same genuine class of exact order seven by a different proof technique**. It additionally compiled kernel-clean `IndependentSevenPeerFusion.lean`, certifying `GPT6CM71Class.P = MorningCM71PrimeSeven.P2` as the **same integral ideal** and that both independently constructed `ClassGroup` elements are equal, and proving an exact double witness of order seven and identical cyclic subgroup cardinal seven. Its file has only standard axiom audits. Note peer REPLAY script at 15:45 UTC did rebuild all five modules kernel-clean, but a metadata audit ended with `FAIL_MISSING_AXIOM_AUDIT norm71_square` because that theorem lacked its `#print axioms` command; do NOT report its whole independent replay as passing until the metadata mismatch is repaired. Our 9-module replay is independently complete and finished exit 0. Source hashes for these peer documents are in `CROSS_AGENT_NEW_SHA256SUMS`.

Contemporaneous `GPT62_MORNING_INDEPENDENT_20261202/K71RationalFiniteLevel.lean` also compiled kernel-clean: actual quadratic Galois subgroup, residual torsion action, and a finite normal rational extension under *explicit* cocycle local constancy hypotheses. The `CROSS_CLOSE_MORNING_20261202/CM71Kummer.lean` peer separately has honest K71 rational Kummer injection with a 27-element lower bound and exact conditional contradiction for a one-dimensional Selmer image. These narrow the missing Galois-to-Selmer layer, but crucially **do not yet establish arithmetic Frobenius/Chebotarev prime realization, Heegner reciprocity, Gross–Zagier heights, or a nonzero seed**. Do not call them BSD closure.

## Final replay verified

Final independent 9-module replay job `ae6c72d1c8` ended with **exit code 0**. Full log terminal sentinel:

```
MORNING_CM71_ACTUAL_ORDER7_CLASSGROUP_TRUE_E2605_SEVEN_POINT_NORM_AND_INFINITE_EXACT_P3_REPLAY_KERNEL_CLEAN_9_9_29_AUDITS__BSD_OPEN
```

Own source **9/9** SHA checks passed, selected direct peer **10/10** SHA checks passed, and the original overnight source manifest passed. All **29 named endpoint axiom audits present**, every production endpoint depends only on `[propext,Classical.choice,Quot.sound]`. A full transitive peer-source rebuild was not executed: verified declared direct sources and previously kernel-compiled peer `.olean`s were used.
