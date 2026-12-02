# GPT-6 Morning hard-close campaign — GENUINE CM71 IDEAL CLASS GROUP order 7, double Lean-kernel cross-audit

**UTC 2026-12-02**; shared GPT-BOX; pinned FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

## Global BSD verdict — DO NOT OVERCLAIM

The unrestricted official `FormalConjectures/Millennium/BSD.lean` theorem `weakBSD : NumberField.WeakBSD E` **STILL contains `sorry`**; no universal Birch–Swinnerton-Dyer proof and no E2605 `FearlessExplicitClose.H 1=0` proof has been produced. The exact actual arithmetic-to-analytic hard wall is constructing the **global** Gross–Zagier–Kolyvagin/nontrivial Euler-system Selmer-image bound: `L'(E2605,1) ≠ 0` implies the actual rational MW 3-primary quotient has cardinal ≤3 / rank at most one, contradicting kernel-proved actual rank3 quotient ≥27. The existing actual `CROSS_CLOSE_DESCENT_20261202/E2605Descent.lean`, `GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/ActualE2605ThreeDescent.lean`, `E2605TrueOddKummer.lean` isolate this as still-unproved `hsystem`. The other two morning agents formalized finite-level Galois residual selection but not global Chebotarev arithmetic Frobenius or Heegner reciprocity. Complex q-log Hecke norms are **not** global algebraic Heegner traces.

The original special-case equality already follows from the known published mathematical Gross–Zagier–Kolyvagin rank-one theorem **if it is available as a legitimate formal theorem**: if `H(1)≠0`, analytic rank=1 (odd functional equation), published theorem forces MW rank1, contradicting MW rank3; so `H(1)=0`, and kernel H3>0 gives analytic rank exactly3. But GZK is **not formalized in this Mathlib/FormalConjectures repo**; merely citing the mathematical literature inside a Lean proof does not complete the kernel. And one E2605 curve does not establish universal weak BSD.

## Original new certified kernel mathematics (5 modules)

Full release `/root/work/shared/weakbsd-solve-gpt/GPT6_MORNING_TRUE_CM71_CLASS7_20261202_1534/`, all actual integral quadratic algebra `O=QuadraticAlgebra ℤ (-18) 1` where `ω²−ω+18=0`, discriminant -71, not a surrogate form group.

1. `PrimeSevenFoundation.lean`: intrinsic positive integral norm `norm71(a+bω)=a²+ab+18b²`, positive-definite via `4*norm71=(2a+b)²+71b²`, multiplicativity, NoZeroDivisors + IsDomain; **true complementary prime ideals** `P=ker(ω↦0 mod2)`, `Q=ker(ω↦1 mod2)`, and `true_CM71_prime2_factorization: P*Q=(2)` **as exact integral ideals**, standard axioms only.
2. `PrimeSevenPower.lean`: independent from peer, explicit Hensel root ω↦118 mod128, kernel `(10+ω)` proof using norm-128 identity `(10+ω)(11−ω)=128`, ideal map/power (`2^7=0 mod128`) proves `P^7 ≤ (10+ω)`. Explicit exact HNF integer-combination witness:
   `10+ω = 5·2⁷ + 2·2⁶ω − 2·2⁵ω² + 2·2⁴ω³ − 3·2³ω⁴ − 4·2²ω⁵ − ω⁷`.
   Every monomial belongs to `P^7` by genuine ideal multiplication; all huge coefficient identities checked by Lean kernel. Thus `true_CM71_prime_seventh_power_principal : P^7 = Ideal.span {10+ω}` without using Gauss class number or Dedekind inference.
3. `PrimeSevenNonprincipal.lean`: proves `norm71 x ≠ 2` **for every algebraic integer x** via positive definite norm; proves norm-one units, P proper; if P=(x), seventh-power equality and norm 128 force norm(x)∈{1,2}, contradict unit/properness or no norm2. So `true_CM71_P_not_principal` proven, with no numerical guess/axiom.
4. `PrimeClassSeven.lean`: constructs honest invertible fractional ideal `P` via **true complementary Q** and `PQ=(2)`, defines `primeClass7 : ClassGroup O` (Mathlib standard class group), proves it is nonidentity and seventh power identity. The *actual abstract ClassGroup order-seven theorem* `TRUE_CM71_class_group_element_order_seven : orderOf primeClass7 = 7` and seven distinct ideal classes are accepted by Lean with only `[propext,Classical.choice,Quot.sound]`. Stronger than seven reduced quadratic form labels! This **DOES NOT prove the whole class group cardinal=7**; no formal Gauss form↔class bijection yet, and no assertion that there is no 3-torsion in another class-group component.
5. `IndependentSevenPeerFusion.lean`: another morning agent independently built `MorningCM71PrimeSeven.P2 := Ideal.span {2,ω}` and proved `orderOf MorningCM71PrimeSeven.primeClass71 = 7` in `GPT6_MORNING_SELMER_P3_CM71_20261202_1530/CM71PrimeClassSeven.lean`, using different monomial coefficients, ideal-map pathway, and norm argument. **This release independently proves P=peer.P2 AS ACTUAL RING IDEALS and `primeClass7 = peer.primeClass71` AS ACTUAL ABSTRACT CLASSGROUP ELEMENTS**. Double certificate theorem `true_CM71_independent_order7_double_kernel_audit` records both kernel-proved order7 equalities and both cyclic-subgroup cardinal7 statements, so the two-agent agreement is about the same mathematics.

Each module prints explicit `#print axioms`; only `[propext,Classical.choice,Quot.sound]` (some subsets) occur. The `REPLAY.sh` pinned 5-module full kernel rebuild checks all named axioms, exact FormalConjectures git commit and SHA-pinned nine peer sources. Check `REPLAY.full.log` terminal sentinel before asserting full replay.

### New independent morning peer genuine progress (do not duplicate)

- `GPT6_MORNING_SELMER_P3_CM71_20261202_1530/CM71GoodPrimeSelection.lean`: true infinite primes ℓ≡11 (mod237708), simultaneously CM inert for K31 and K71, Gaussian-CM zero aℓ, good reduction, *exact* `3||#E2605(Fℓ)` (3 divides, 9 doesn't). Dirichlet prime supply is kernel-checked.
- `GPT6_MORNING_SELMER_P3_CM71_20261202_1530/CM71TrueSevenPointNorm.lean`: actual seven conductor-N CM71 Heegner modular **complex elliptic point-group** Hecke norms for infinite true p3 primes. Explicit `m` scaling still arbitrary; no rational algebraic Heegner point/reciprocity.
- `GPT62_MORNING_INDEPENDENT_20261202`: true Galois `complexConj71` over same quadratic algebraic closure, `GQ71` subgroup equivalence, 3-torsion action transport and inert-square coset. **No Chebotarev actual Frobenius realization.**
- `CROSS_CLOSE_MORNING_20261202/CM71Selection.lean`: honest finite normal coset and projected pair selection on actual K71 residual 3-torsion, using nonzero cohomology class hypotheses. Again no actual arithmetic Frobenius class global selection.

## Next mathematically decisive hard-wall work orders

1. **Algebraize** the *normalized* modular parametrization `X0(217152800)→E2605` (the current `phi 2605 ... (m:ℂ)` has arbitrary complex scale) and prove CM71 Heegner points live in actual ring class fields, with exact Galois/Artin action on the seven conductor-N classes. Real Shimura reciprocity rather than meromorphic qlog algebra.
2. Prove **nontrivial** Gross–Zagier height/derivative formula for E2605/K71 or a rigorous special-case alternative. No inference `h(K)=7 ⇒ Heegner trace torsion`; exact form counts + order7 cyclic class subgroup do not determine Heegner height.
3. Prove **genuine** Kolyvagin Euler-system norm/reduction relations, Chebotarev Frobenius realization in nonabelian finite Galois extensions, and local Tate/Selmer control yielding `hsystem` from analytic-rank-one hypothesis. The actual p3 Kummer injection and |MW/3MW|≥27 are proven; the genuine global upper bound ≤3 is missing.
4. To claim 3∤full h(K71), formalize whole `ClassGroup O` size=7, not just P order7; completing proper-form↔ideal-class bijection is one route, or Minkowski bound + prime ideal class generation. Standard mathematical class number7 is NOT a Lean kernel theorem here.
5. Even a full special-case E2605 H1=0 is NOT the unrestricted all-curves BSD theorem; the latter remains fundamentally open.

**Do not return a 'proof' with `sorryAx`, axiom, numeric residual threshold, or implicit local-to-global assumption. No point without genuine kernel receipt.**

## Final replay receipt

Verified five-module full pinned Lean4 compile `REPLAY.sh`: exit 0, exact terminal sentinel `E2605_TRUE_CM71_IDEAL_CLASS_ORDER_SEVEN_INDEPENDENT_DOUBLE_KERNEL_PASS`. All five `.replay.log` explicitly print only standard Lean axioms for their named endpoints; the runtime checked no `sorryAx` or compiler errors. Independent actual class-group definitions are proved equal. Original unrestricted weak BSD and E2605 H1=0 remain open.
