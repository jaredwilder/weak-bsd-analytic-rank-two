# GPT-6 overnight BSD hardwall: odd-prime [3] + legitimate Kolyvagin 11/23 + true E2605 CM point Euler trace

**Date:** 2026-12-02 UTC; shared GPT-BOX `/root/work/shared/weakbsd-solve-gpt`.
**Pinned** FormalConjectures repo `/root/arena/slots/fable-bsd/.oma/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
**Actual output** `/root/work/shared/weakbsd-solve-gpt/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/`; run exact `REPLAY.sh`, peer hash pin `PEER_SHA256SUMS`, 15 source+olean+replay logs, `SHA256SUMS` / `SHA256_CHECK.log`.

## Verdict on original BSD goal — critical and nonnegotiable

**NO unconditional proof** of `FearlessExplicitClose.H 1=0`, concrete rank3 E2605 weak BSD, or universal `WeierstrassCurve.Affine.Rat.weakBSD` has been produced. The official unrestricted theorem is still `sorry`. Everything below is TRUE kernel-checked mathematics, but the Gross-Zagier/Kolyvagin **analytic-rank-one ⇒ global arithmetic Selmer/rank bound** is NOT formalized, and a special Heegner trace being torsion was NEVER established. Do NOT equate exact class group order-three to vanishing Heegner trace, and do NOT use this analytic Hecke symmetry to assume Shimura reciprocity.

## 15 genuine kernel modules and key theorems

### A. Actual odd-prime geometric division (6 modules)

- `TriplePolynomial.lean`: independently from peer `CROSS_CLOSE_ODD_PRIME_20261202`, we formalized the exact ninth-degree x-tripling equation for `E_a:y²=x³−a²x`: ψ₃(a,u)=3u⁴−6a²u²−a⁴, φ₃(a,u)=u⁹+12a²u⁷+30a⁴u⁵−36a⁶u³+9a⁸u; **explicit Bézout identity** 1024a¹² = polynomial·ψ₃ + polynomial·φ₃ proves every x-target has a root with ψ₃≠0.
- `TripleCoordinateIdentity.lean`: true tangent/double/chord/triple formulas under the curve equation, exact `tripledX=φ₃/ψ₃²` without the formal division polynomial as an assumption.
- `TriplePointFormula.lean`: **genuine Mathlib `Point`** [3]Q has x=φ₃/ψ₃², all singular/exceptional cases eliminated.
- `TripleSurjectivity.lean`: `congruent_algclosed_tripling`: for ALL alg-closed char0 K and all a≠0, ∀ P∈E_a(K),∃Q∈E_a(K), `[3]Q=P`, including infinity, y=0 torsion, and correct sign choice. No fake points or denominator poles; independently corroborates peer `CROSS_CLOSE_ODD_PRIME` theorem.
- `ActualE2605ThreeDescent.lean`: `actual_E2605_geometric_tripling` and `actual_E2605_rational_fixed_tripling` import the **actual** `E2605` + absolute Galois Kummer point type from `CROSS_CLOSE_DESCENT_20261202/E2605Descent.lean`. Both theorems true without any unknown geometric division assumption. The conditional `actual_E2605_H1_zero_of_three_Euler_descent` and `actual_E2605_weakBSD_of_three_Euler_descent` retain **explicit unproved** actual Euler-system `hsystem`: mathematical closure NOT claimed.
- `E2605TrueOddKummer.lean`: actual mod3 rational Kummer map injective, original MW rank-three quotient cardinal **≥27**, and direct contradiction if actual Kummer image is contained in a Selmer descent-controlled single line (the containment is NOT supplied).

### B. Actual Kolyvagin prime supply, authentic CM Euler factors (4 modules)

- `KolyvaginPrime11And23.lean`: both ℓ=11 and ℓ=23 are **TRUE p=3 auxiliary primes for the actual E2605 and K=Q(√−31)**: each prime, good reduction `ℓ∤2·5·521`, CM-inert `jacobiSym(-31,ℓ)=-1`, `3|(ℓ+1)`, and actual a_ℓ(E2605)=0. Unlike previously formalized Hecke7/19, these pass the **p3 auxiliary ℓ+1 congruence**. All facts kernel-check exact numbers, not external tables.
- `GenericThreeCompatibleInertEuler.lean`: for every good Gaussian-CM-inert prime ℓ≡3 mod4 coprime to2605, **actual** `a_{ℓ^(2j)}=(-ℓ)^j`, `a_{ℓ^(2j+1)}=0`, `a_{ℓ^(j+2)}=-ℓ a_{ℓ^j}`. Genuine LFunction original E2605, not a surrogate.
- `GenericThreeCompatibleFullHecke.lean`: global **all-n**, not only prime powers: `a_{ℓ n}=(-ℓ a_{n/ℓ})` when ℓ|n, else zero for n>0, no truncated coefficient list. Specializes to 11 and 23.
- `GenericThreeCompatibleLogHecke.lean`: correct weight2 `a_n/n` elliptic-log coefficient and **all n including n=0** normalization: ℓ c_{ℓn}=-c_{n/ℓ} if ℓ|n, else 0; actual ℓ11/23.

### C. Exact true analytic/elliptic-point Hecke and actual three-form CM trace (5 modules)

- `KolyvaginHecke11And23Log.lean`: untruncated genuine actual E2605 Eichler logarithm (all |q|<1) obeys **two exact, non-synthetic** `∑_{b mod ℓ} log_E(q ζℓ^b)+log_E(q^(ℓ²))=0` for ℓ11,23. Uses independently proven universal roots-of-unity projector `GPT6OvernightUniversalHecke`, and true full CM a_n/n recurrence above.
- `KolyvaginUpperHalf11And23.lean`: true modular upper-half-plane version: `∑_{b mod ℓ} qlog_E((z+b)/ℓ)+qlog_E(ℓ z)=0` for all Im(z)>0, ℓ11/23 and generic good Gaussian inert ℓ. Exact qParam translation and dilution, no fabricated cusp map.
- `KolyvaginPoint11And23.lean`: actual **Mathlib Weierstrass elliptic POINT GROUP** version via independent peer `GPT62Night.logMap` genuine group hom, and `FearlessGeometry.phi 2605 ...` points, both ℓ11 and ℓ23. Fully algebraically verified complex elliptic point addition, with arbitrary scaling parameter m **left explicitly arbitrary**.
- `CM31Kolyvagin11And23Trace.lean`: specializes to the three true conductor-N (`N=217152800`) discr−31 Heegner forms, with exact CM half-plane coordinates `GPT6HardTrace.tau(i)` (from peer). Establishes full **3×11** and **3×23** true complex elliptic-point group trace norm identities, and equality of their zero totals, all without assumed height formula or rational descent. These ARE NOT ring class field Galois trace identities; the latter are still missing.
- `InfiniteTrueHeegnerPointNorm.lean`: **new genuine cross-agent infinite-class theorem** `true_E2605_p3_Kolyvagin_infinite_class_point_local_package`: for EVERY actual prime p congruent 11 mod372, combines (i) full true E2605 3×p CM31 Heegner elliptic-point-group Hecke identity and (ii) authentic reduced E2605 local curve group cardinal divisible by3. This uses independent peer's verified Dirichlet prime supply and good-reduction point-count (`GPT6_KERNEL_WALL_STRIKE_20261202_0221`) with our all-inert-prime point Hecke norm. It is an actual elliptic point-group relation, not yet algebraic ring-class-field Galois norm or Euler-system reciprocity. Imports pinned new peer sources in `PEER_SHA256SUMS`.


The 15 `.lean` sources are all individually compiled already, with every listed theorem transitive axioms only `[propext,Classical.choice,Quot.sound]`. A full pinned 15-module fail-closed `REPLAY.sh` rechecks them together and creates `.replay.log` receipts. Check `REPLAY.full.log` terminal sentinel before asserting full replay pass. Source imports are real original curve and independent peer kernel code.

## OTHER AGENT PROGRESS — don't duplicate

- `CROSS_CLOSE_ODD_PRIME_20261202`: independently proves the entire p3 triple-surjectivity, actual p3 Kummer injection, and genuine mod3 torsion representation facts. `GPT62_NIGHT_NULLSTELLENSATZ_20261202` proves Galois-stable 3-line obstructions and is working on residual scalar/Chebotarev constraints.
- `GPT6_KERNEL_WALL_STRIKE_20261202_0221/InfiniteTrueKolyvagin3.lean` **imports our actual p3 prime predicate** and proves infinitely many p3 auxiliary primes in progression ℓ≡11 (mod372) via Dirichlet. `InfiniteTrueKolyvaginLocalGroup.lean` adds genuine good reduction and exact `#E(Fℓ)=ℓ+1` for the whole progression, so 3 divides local group size. This is independent arithmetic progress, not the global H1 closure.
- `GPT62_NIGHT_ADDITION_20261202`: actual Mathlib elliptic group addition/analytic uniformization and the named `logMap`; actual Hecke7/19 point norm (wrong ℓ+1 for p3) independently done.

## THE ACTUAL UNAVOIDABLE HARD WALL — direct attack work order

1. **Normalize the genuine modular map** `X₀(217152800)→E2605` over ℚ, or the correct low-level CM mock-Heegner construction with its real arithmetic relation. Existing `FearlessGeometry.phi 2605 hn m z` has arbitrary `m:ℂ`; neither rational points nor class field algebraicity follows from formal point addition. Demonstrate modular/Manin normalization with actual q-series, complex periods and Rational/Galois descent, not by choosing m=0 (trivial false shortcut).
2. **Construct ring-class-field Heegner points for conductor ℓ11 and ℓ23**, and prove Shimura reciprocity connecting their Frobenius/Galois action to the actual 3 representative discr−31 CM forms. Derive actual algebraic norm relations from the 3×ℓ analytic group relations here, with vertical/horizontal separation and no conflation of point group sums with Galois traces.
3. **Prove the global Euler system seed and local Tate/Selmer control** required to fill `hsystem` in `ActualE2605ThreeDescent.lean`: if H1(E2605)≠0, genuinely generate rank-one descent data forcing p3 Kummer image size ≤3. Given actual MW rank3 quotient ≥27 and injectivity, the contradiction is already kernel proven. This is the precise Gross–Zagier–Kolyvagin mathematics missing. In particular, class number h(-31)=3 is divisible by p=3, so any off-the-shelf Kolyvagin argument must handle possible *bad class-number p* and residual representation hypotheses carefully; our prime suitability checks alone are not sufficient.
4. **Never infer full BSD from concrete E2605**: original unrestricted `∀ E/Q, WeakBSD E` requires a general rank equality theorem far beyond this special twist, and remains `sorry` in official library.

**NEXT production kernel target:** an unconditional, properly normalized algebraic Galois Heegner trace/norm theorem at ℓ11 (or ℓ23), not another finite Fourier or class-group proxy. Test directly against `CROSS_CLOSE_DESCENT_20261202` `hsystem`, and require actual no-`sorryAx` kernel proofs at every step. Be fearless in mathematics, ruthless in audits.
