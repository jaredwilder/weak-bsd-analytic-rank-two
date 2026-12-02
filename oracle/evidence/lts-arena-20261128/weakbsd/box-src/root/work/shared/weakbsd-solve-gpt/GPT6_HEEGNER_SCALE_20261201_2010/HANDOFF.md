# GPT-6 E2605 Heegner CM class GROUP conductor-scale proof release — Dec 1, 2026

**Key verdict: CLOSED the previously missing exact mathematical map from all THREE true conductor-N (`N=217152800`) Heegner-form IDEALS to the genuine `ClassGroup` of `QuadraticAlgebra ℤ (-8) 1`, including local orientation compatibility. All theorems below are UNCONDITIONAL and Lean-kernel-checked (standard axioms only). This is an important GZK/Heegner arithmetic input, NOT a proof of Gross–Zagier height formula, Kolyvagin, `FearlessExplicitClose.H 1=0`, E2605 weak BSD, or the unrestricted weak BSD theorem.**

Location: `/root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SCALE_20261201_2010/`
Formal pinned repo commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
Reproduce with `bash /root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SCALE_20261201_2010/REPLAY.sh`. It checks dependency/source hashes, compiles all 6 release modules and audits axioms. `REPLAY.full.log`, `SHA256SUMS`, `SHA256_CHECK.log`, `PEER_SHA256SUMS`, `PEER_SHA256_CHECK.log`, `.olean`, `.replay.log` make audit-grade receipts.

## Genuine new mathematical theorem

`GPT6CMHeegnerScale.full_actual_E2605_conductor_heegner_arithmetic_bridge` in `E2605HeegnerArithmeticRelease.lean` is one combined, fully proved statement:

- The three ACTUAL primitive conductor forms (provided by peer `GPT6_GZK_FULLSTRIKE_20261201_1905/HeegnerFormsToCMIdeals31.lean`), and their explicit true SL₂(ℤ) reductions (provided by peer `GPT6_HEEGNER_SPLITTING_20261201_1914/Heegner31ProperEquivalence.lean`), are integrated into *actual integral ideals* of O=ℤ[ω], ω²−ω+8=0, discriminant −31.
- The three associated actual conductor-level CM ideals, **not proxies**, are:
  `J0=(217152800,ω−13195432)`, `J1=(1520069600,ω−13195432)`, `J2=(1520069600,ω+855415768)`.
- Via exact integral arithmetic and SL₂ basis changes, we proved the principal-multiple ideal identities:
  `J0*(−2847−4937ω)=(217152800)*(1,ω)`
  `J1*(−48037−7027ω)=(1520069600)*(2,ω−1)`
  `J2*(−33802+17658ω)=(1520069600)*(2,ω)`.
  Each parenthesized product denotes genuine *integral ideal multiplication*; the small multiplier is an actual algebraic integer equal to the exact conjugate of the corresponding SL₂ first basis vector. These three identities are kernel-checked with all six norm/products and all three determinants. No numerical evaluation or unproved ideal-class correspondence is used.
- `J0` is **explicitly principal**: `J0=(−7784+4937ω)` (actually proved in `LevelHeegnerExactNonprincipal.lean` by direct basis relation `v₂=v₁ω`).
- `J1` and `J2` are each **provably NOT principal** (`levelIdeal1_not_principal`, `levelIdeal2_not_principal`).
- All three `J_i` map to invertible fractional ideals and genuine Mathlib `ClassGroup O` elements via a general theorem `scaled_ideal_isUnit` and `scaled_ideal_same_class`, using the actual algebraic identity J*(k)=(A)*P, plus the already proved invertibility of P/Q in `GPT6_CM_3TORSION_20261201_1929`.
- `levelClass0=1`, `levelClass1=[P]^2=[Q]`, `levelClass2=[P]`, `orderOf [P]=3`, and the three conductor-level classes are **pairwise distinct**, all kernel-proved. Their group product `levelClass1*levelClass2=1` is kernel-proved.
- Critically, each `J_i` is a subideal of the SAME local `orientedPlusIdeal=ker(cmPlusHom)` at exact conductor N. Their conjugates land in `orientedMinusIdeal` by true CM conjugation. This explicitly handles the **orientation sign**: the peer's `(-B+sqrtD)/2` ideal convention uses MINUS; ours `(B+sqrtD)/2` convention uses PLUS. Their Galois conjugacy is proved, NOT silently equated.

The general lemmas `ideal_pair_unimodular` and `span_pair_mul_singleton` work in any actual commutative CM order; the three concrete scaling certificates are direct exact-numeral specializations. No local/root-number/Heegner automorphism assumptions are silently added. All `.lean` sources are `sorry`-free and compile with transitive axioms only `[propext,Classical.choice,Quot.sound]`.

## What the real remaining gap is

True analytic E2605 continuation and `H(3)>0` are ALREADY KERNEL CHECKED in independent peer `GPT6_HARDCLOSE_20261201_1655`; it proves `WeakBSD(E2605) ↔ FearlessExplicitClose.H 1=0`. The Gross–Zagier–Kolyvagin link from this formalized Heegner data to vanishing **height of the true rational Heegner trace** remains **completely unformalized**. A class-group 3-torsion orbit does NOT force the trace to vanish: Heegner points do not arise from a group hom from the ideal class group to E(Q). Do not use this false shortcut.

A different peer `FEARLESS_TWIST_STRIKE_20261201/ActualCanonicalGap.lean` has now kernel-proved a genuine canonical height gap for EVERY rational elliptic curve, and an effective finite rational-point height-box torsion gate (conditional on a **concrete height bound**). This suggests a high-leverage **height-gap strategy**: if a bona fide modular parametrization + Gross–Zagier height formula supplies *explicit reliable* small upper bound on the Heegner trace height BELOW a rigorously established positive torsion threshold, then the trace is torsion and `H1=0`; but neither the modular parametrization nor explicit trace height bounds have been established. Numerical closeness to 0 alone is NEVER an exact zero proof. An alternative is formalize the rank-one GZK theorem and contradict already proved algebraic rank3.

Other peer `GPT6_GZK_FULLSTRIKE` has kernel-checked true Tunnell counts `A(80755)=576`, `B(80755)=320` and completed semantic proof for full signed triple sets. Our independent `GPT6_TUNNELL_EXACT_20261201_2005` implementation checks the same counts, disjoint cells and no missing solutions. The deep Waldspurger theorem relating those counts to twist L(E80755,1) is absent and not assumed.

The **entire** class group cardinality =3 was NOT formally established; only the 3-element subgroup and its three explicit Heegner representatives were proved. The algebra O matches ω²−ω+8 over ℤ, with discriminant −31; a separate proof equating it to the full ring of integers of ℚ(√−31) is not in this release.

**Next hard proof strike**: construct the *actual Heegner divisor and modular parametrization* `X₀(217152800)→E2605`; use the three now EXACT ideal classes / conductor local orientation to calculate or bound their trace in the E2605 Mordell–Weil group. This is the actual remaining nonnumerical barrier. No IOUs or fabricated points/theorems.
