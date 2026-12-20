# Birch and Swinnerton-Dyer

**Jared Wilder · Formal arithmetic geometry · Lean 4**

![Birch and Swinnerton-Dyer research program](docs/bsd-overview.svg)

This is a formal mathematics program working on the Birch and Swinnerton-Dyer conjecture through explicit elliptic curves, exact analytic certificates, reusable arithmetic geometry and an unrestricted strong-BSD development. The repository holds the Lean proofs, the original compiler receipts, the computational certificates and the mathematical constructions behind them.

| **21** | **6** | **203** | **459** | **11,432** |
|:---:|:---:|:---:|:---:|:---:|
| Unconditional weak-BSD curve theorems | Curves of analytic rank two | Kernel-checked source modules in the 14 research packages | Endpoints in those packages with a transitive `#print axioms` receipt | Distinct names with standard-axiom receipts in the wider historical estate |
| [All curve receipts](docs/CURVE_RECEIPTS.md) | [Rank-two proofs](#analytic-rank-two) | [Package table](#research-packages) | [Trust and replay](#proofs-and-reproducibility) | [Historical theorem index](docs/receipt-index/README.md) |

The final declaration of every curve theorem, and every package endpoint, has a transitive axiom report that lists only `propext`, `Classical.choice` and `Quot.sound`. None of them depends on `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`, so no `native_decide` appears anywhere in their dependency cones. A few development receipts also print superseded variants that do depend on `sorryAx`; for example, the E5 output lists `E5_weakBSD_B2` beside the clean final `E5_weakBSD`. Those variants are kept as history and are not counted. The 11,432-name count covers the broader historical corpus, which includes work outside BSD. It is not a count of BSD-specific results.

**Explore:** [Status](#status-at-a-glance) · [Curve theorems](#curve-specific-weak-bsd) · [How E34 closes](#how-e34-closes) · [General theorems](#general-theorems) · [Exact certificates](#exact-analytic-certificates) · [Mathematical library](#mathematical-library) · [Research packages](#research-packages) · [Strong BSD](#unrestricted-strong-bsd) · [Reproducibility](#proofs-and-reproducibility) · [Credits](#credits-and-provenance) · [Citing](#citing-this-work)

## Status at a glance

| Status | Curves and statements | What is proved |
|---|---|---|
| **Closed: unconditional weak BSD (21 curves)** | Rank two: $E_n$ for $n = 34, 41, 137, 257, 313, 353$. Rank one: $n = 5, 13, 29, 37, 53, 61$. Rank zero: four curves in 32a, four curves in 36a, and $E_3$. | FormalConjectures' own `WeakBSD` statement for each curve, with standard axioms only. |
| **Exact algebraic rank, weak BSD not yet closed** | Rank two: $n = 457, 761$. Rank zero: $n = 11, 19, 43, 59, 67$. | Exact Mordell–Weil rank in Lean, and Farey central-value certificates for 457 and 761. The `E457Final` and `E761Final` attempts stopped on import errors, which the [Dec 4 inventory](evidence/bsd-native-cusp-strike-20261204/CLAUDE_DEC4_DELTA.json) records. |
| **Open reduction gate: $E_{2605}$** | $E_{2605}: y^2 = x^3 - 2605^2x$ and its base change to $K = \mathbb Q(\sqrt{-31})$ | Unconditional $\mathrm{rank}\,E_{2605}(K) \ge 3$. Global $L$-function factorization $L(E/K,s) = L(E,s)\,L(E^{(-31)},s)$ at every prime. A bundled weight-two cusp form of level $217152800$. Real cusp descent. The $\Delta=-31$ CM class field. Unramified Kummer detection. Algebraic descent of the level-32 map at the CM inputs. The proved equivalence $\mathrm{deriv}\,L\,1 = 0 \iff \mathrm{WeakBSD}(E_{2605})$. **Open:** the vanishing $\mathrm{deriv}\,L\,1 = 0$ itself, or the Gross–Zagier and Kolyvagin route to it. |
| **Open universal targets** | `Rat_weakBSD_whole` (weak BSD for every $E/\mathbb Q$) and `fullBSD_Q` (strong BSD for every $E/\mathbb Q$) | Active development. The universal weak-BSD frames still depend on `sorryAx`, and every log says so. The best strong-BSD whole-proof file compiles with five kernel errors. See [Strong BSD](#unrestricted-strong-bsd). |

## Curve-specific weak BSD

For an elliptic curve $E$ over $\mathbb Q$, the formal weak-BSD result establishes meromorphic continuation of the Hasse–Weil $L$-function and

$$
\boxed{\mathrm{ord}_{s=1}\,L(E,s)=\mathrm{rank}\,E(\mathbb Q).}
$$

The repository records **21 unconditional curve-specific closures** across analytic ranks zero, one and two. Every curve has a source-and-receipt entry in the [complete proof register](docs/CURVE_RECEIPTS.md).

### Analytic rank two

For the congruent-number family $E_n:y^2=x^3-n^2x$, six final Lean theorems prove that the analytic rank and the algebraic rank are both exactly two. Each one proves central vanishing from an exact character-twisted boundary sum of modular periods. It proves $L'(E_n,1)=0$ from the functional equation, and $L''(E_n,1)\neq0$ from a kernel-checked lower bound on a log-squared Mellin moment. It joins these to a Lean Mordell–Weil proof that the rank is exactly two.

| $n$ | Final theorem | Central zero | Second-derivative certificate | Lean proof | Original compiler receipt |
|---:|---|---|---|---|---|
| **34** | `E34Cert.actual_E34_weakBSD` | 136-term $\chi_{136}$ boundary sum | 300 coefficients, 22 nodes, 21 signed panels, lower bound $6821/100$ | [E34FullClose.lean](evidence/bsd-e34-full-close-20261203/E34FullClose.lean) | [Final replay](evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) |
| **41** | `E41_weakBSD_final` | 41-term $\chi_{41}$ boundary sum | 300-coefficient head, lower bound $100$ | [E41Final6.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Axiom report](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) |
| **137** | `E137_weakBSD_final` | 137-term $\chi_{137}$ boundary sum | 1,099-coefficient head, lower bound $400$ | [E137Final_c.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Compilation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) |
| **257** | `E257_weakBSD_final` | 257-term $\chi_{257}$ boundary sum | 2,099-coefficient head, lower bound $900$ | [E257Final.lean](solve/gapiso/rank2final/E257Final.lean) | [Compilation](solve/gapiso/rank2final/E257Final.log) |
| **313** | `E313_weakBSD_final` | 313-term $\chi_{313}$ boundary sum | 2,599-coefficient head, lower bound $1000$ | [E313Final.lean](solve/gapiso/rank2final/E313Final.lean) | [Compilation](solve/gapiso/rank2final/E313Final.log) |
| **353** | `E353_weakBSD_final` | 353-term $\chi_{353}$ boundary sum | 3,499-coefficient head, lower bound $500$ | [E353Final.lean](solve/gapiso/rank2final/E353Final.lean) | [Compilation](solve/gapiso/rank2final/E353Final.log) |

For $n = 41, 137, 257, 313, 353$, the certificate is `logsq_pos_of_cert` in each curve's bridge module (for example [E257Bridge.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/bridgefam/E257Bridge.lean)). It bounds the first $K$ terms of $\int_1^\infty(\log t)^2F(t)\,dt$ from below by the stated constant. It then bounds the remaining tail by $\frac{4}{c^3(K+1)}\,e^{-c(K+1)}\,(1-e^{-c})^{-1}$, using $|a_k|\le(k+1)^2$ with $c = 2\pi/\sqrt{32n^2}$. The kernel checks that the tail is smaller than the head bound. The central sums run over the twisted Farey boundary of $f_{32}=\eta(4z)^2\eta(8z)^2$ on $\Gamma_0(32)$.

### How E34 closes

The proof for $E_{34}: y^2 = x^3 - 1156x$ is the most self-contained rank-two closure in the repository. It is split across the [central-strike package](evidence/bsd-e34-central-strike-20261203) (5 modules, 17 audited endpoints) and the [full-close package](evidence/bsd-e34-full-close-20261203) (80 modules, 115 audited endpoints).

- **No Tunnell or Waldspurger theorem is assumed.** The central value $L(E_{34},1)=0$ is proved exactly. `E34FareyLink.quadraticCharacter136_boundary_sum_vanishes` shows that the 136-term sum $\sum_{a=0}^{135}\chi_{136}(a)\,(B(a/136)-B_\infty)$ vanishes for every period function $B$ satisfying the period law. The input is the certified conductor-136 complex Farey data. `E34Central.actual_E34_central_zero` turns this into `actualE34AnalyticL 1 = 0`.
- **$L'(E_{34},1)=0$ is proved, not assumed.** `E34Fricke.W_fricke` proves the explicit conductor-136 Fricke transformation $W(-1/(136^2z)) = -(136z)^2\,W(z)$ by a quarter-shift permutation argument. `E34Fricke.completed_FE` gives the completed functional equation $\Lambda(s)=\Lambda(2-s)$. `E34Fricke.completed_deriv_zero` gives the vanishing first derivative, and `E34Lower.analytic_rank_ge_two` concludes analytic order at least two.
- **$L''(E_{34},1)\neq0$ comes from a kernel-checked certificate.** `E34Cert.certified_second_moment` proves the certified **lower** bound
  $$
  \frac{6821}{100}\;\le\;\int_1^\infty(\log t)^2\,f(t)\,dt .
  $$
  The 21 signed panels cover $[1,150]$. Their cumulative lower bound turns positive on the panel $[20,25]$, and the three panels on $[75,150]$ are each $\ge 0$. On $[150,\infty)$ the kernel proves $q(C,150)\le 49/50000<1/1000$ (`E34Cert.nodeq21`). First-coefficient domination then makes the integrand positive there (`E34Cert.far_positive` and `tail_nonneg` in `AssemblyCore.lean`). The 300 native Hasse–Weil coefficients, zeros included, are verified inside the kernel across 30 `TableShard` modules (`fast_correct`, `table_correct`, `actual_table`). `PanelCore` supplies exact exponential and logarithm enclosures with a signed positive and negative rational split and a certified quadratic tail. The total moment is not claimed to equal 68.21. The proved statement is the lower bound.
- **The theorem is about the true $L$-function.** `WeakBSD` asserts that *some* continuation $L$ has the right order. `E34Cert.actual_E34_analytic_order_two` pins that existential $L$ to `E34Local2.actualE34AnalyticL` through `hasMeromorphicContinuation.unique`. It proves `analyticOrderAt actualE34AnalyticL 1 = 2`, and `actual_E34_second_derivative_nonzero` proves `iteratedDeriv 2 actualE34AnalyticL 1 ≠ 0`.
- **Kernel decisions only.** Finite checks use `decide` and `decide +kernel`, with 223 `decide +kernel` calls in the full-close modules. There is no `native_decide`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` in the transitive cone. [Exact certificate](evidence/bsd-e34-full-close-20261203/certificate.json) · [Original build](evidence/bsd-e34-full-close-20261203/receipts/fullclose.log) · [Manifest](evidence/bsd-e34-full-close-20261203/MANIFEST.json).

### Analytic rank one

| Curve parameter $n$ | Theorem(s) | Proof and receipt |
|---:|---|---|
| **5** | `E5_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) |
| **13** | `E13_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean.out) |
| **29, 37** | `E29_weakBSD`, `E37_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937_result.log) |
| **53, 61** | `E53_weakBSD`, `E61_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361_result.log) |

The E5 formalization includes the modular and analytic machinery, theta identities, Mellin transforms, algebraic-rank arguments and an exact first-moment certificate in a 14,107-line Lean development.

### Analytic rank zero

Two full isogeny classes and a separate congruent-number curve contribute nine further curves.

| Curves | Formal result | Proof and receipt |
|---|---|---|
| Four curves in **32a** | `W32_weakBSD`, `E32_weakBSD`, `W33_weakBSD`, `W34_weakBSD` | [Proof register](docs/CURVE_RECEIPTS.md) · [32a1 compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.out) |
| Four curves in **36a** | `class36_weakBSD` (four-curve conjunction) | [Class proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) · [Compiler output](docs/receipts/36a/class36_close2.log) |
| $E_3:y^2=x^3-9x$ | `E9_weakBSD_v4` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.log) |

The [curve register](docs/CURVE_RECEIPTS.md) links all four individual 32a proofs, the independent C27/C36 developments, and the complete 36a evidence without double-counting curves.

## General theorems

The curve closures sit inside a wider library of formal statements. Many of them are stated for whole classes of curves rather than single examples.

| Proof engine | Scope |
|---|---|
| **Arbitrary-rank descent** | `weakBSD_rank_of_descent` turns analytic order, rational 2-torsion and an exact descent quotient bound into weak BSD for arbitrary rank. |
| **Rank-two bridge** | `weakBSD_rank_two_of_bridge_descent` connects central vanishing, second-derivative nonvanishing and algebraic descent to exact rank two. |
| **Modularity and transfer** | `weakBSD_of_cuspForm`, `weakBSD_transfer`, `weakBSD_E32_of_minimal` and isogeny-class transfer principles. |
| **Universal reduction** | `Rat_weakBSD_of_modularity1_rank` reduces weak BSD for general elliptic curves over $\mathbb Q$ to its stated period-one modularity and rank-equality inputs. [Proof source](solve/gapiso/whole/FullProofS105.lean). |
| **Exact rank** | Algebraic rank-two proofs for $n=34,41,137,257,313,353,457,761$, and additional rank-zero congruent-number cases $n=11,19,43,59,67$. |
| **A defect in a pinned modularity specification** | `fc_modularity_false` proves that the `modularityConjecture` statement in the pinned FormalConjectures commit, as formalized with $q_N$ coefficients, is false for **every** elliptic curve over $\mathbb Q$. `fc_eigen_false` (level $N\ge2$) and `fc_level_one_false` show that its normalized eigenform cannot exist. `fc_route_collapses` shows that any proof routed through it would be vacuous. The corrected period-one formulation is the input of `Rat_weakBSD_of_modularity1_rank`. [Source](solve/gapiso/whole/FullProofS105.lean). |

[Selected theorem signatures](docs/SELECTED_THEOREMS.md) · [Universal weak-BSD development](solve/gapiso/whole) · [Full mathematical atlas](docs/RESEARCH_ATLAS.md)

## Exact analytic certificates

The rank-two approach combines weight-two modular forms, eta products, theta identities, quadratic twists, rational-cusp sums, integer linear algebra, Mellin integrals and 2-descent. The analytic-rank certificates are exact objects. Numerical experiments are recorded separately.

For the 48-coset modular-symbol calculation on $\Gamma_0(32)$, the **48 × 96 integer relation matrix** has rank 39 and 39 unit Smith factors. Thus

$$
\mathbb Z^{48}/\mathrm{im}(A)\cong\mathbb Z^9.
$$

| Computation | Recorded agreement | Evidence |
|---|---:|---|
| Prime-family Farey certificate versus PARI rank-two results | **37/37** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweep_run.log) |
| Odd squarefree curves below 1000, certificate versus PARI rank classification | **403/403** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweepK_run.log) |
| Rank-zero obstruction against Tunnell expressions | **62/62** | [Original computation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/tunnell400.log) |

The formal certificates, coefficient identities and original experiment code are preserved in [Farey arithmetic](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41), the [theta-series formalization](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/F32Theta.lean) and the [exact arithmetic ledger](stage2/2026-12-02/PASS4_LEDGER_AND_NOVELTY.md).

## Mathematical library

The program has produced a large body of formal arithmetic geometry, algebraic number theory and analysis that stands on its own, apart from the final BSD targets. The classical identities below are formalized here; they are not claimed as new mathematical discoveries. What is new is the formal proof, usually built from first principles without assuming the classical theorem that normally supplies it.

### Eta quotients, Ramanujan and the level-32 primitive

[`bsd-e2605-eta-arithmetic-map`](evidence/bsd-e2605-eta-arithmetic-map-20261205): 13 modules, 33 endpoints.

- **Ramanujan's derivative identity** $\theta E_4 = (E_2E_4 - E_6)/3$, proved from scratch, including the cusp-limit argument (`BSDArith.serre4`).
- **The exact level-two Hauptmodul** $h = \Delta(z)/\Delta(2z)$, with
  $$
  j(z) = \frac{(h+256)^3}{h^2},\qquad j(2z) = \frac{(h+16)^3}{h},
  $$
  and the algebraicity transfer `BSDArith.h_algebraic`.
- **An exact differential identity** for $B = E_2(z) - 2E_2(2z)$:
  $$
  B^{12}\,h^3 = g_2^{12}\,(h+64)^6 ,
  $$
  with the exceptional values $h=-16$ and $h=8$ discharged (`BSDArith.B_twelve`).
- **Explicit eta-quotient coordinates** $(X_r, Y_c)$ on $y^2 = x^3 - x$, matched globally to the elliptic primitive $a\cdot G(z)+b$. The proof uses uniqueness for the differential system, meromorphic continuation and exclusion of lattice poles (`BSDArith.local_match`, `global_match`, `system_unique`).
- **Algebraic descent of the level-32 primitive to $\overline{\mathbb Q}$**, up to translation by 2-torsion (`BSDArith.torsion_translate_match`, `algebraic_primitive`). It is discharged at all three literal conductor-level CM inputs (`BSDArith.actual_CM_primitive`). *Next step:* the full character-twisted sum at the rational translates and the algebraic descent of the whole $E_{2605}$ Heegner trace.

### Native analytic continuation from cusp conditions

[`bsd-native-cusp-strike`](evidence/bsd-native-cusp-strike-20261204): 4 modules, 13 endpoints.

- **Unconditional subquadratic growth for every rational elliptic curve.** For every $E/\mathbb Q$, the native Hasse–Weil $q$-series satisfies $|F(E,z)| \le M/(\mathrm{Im}\,z)^{7/4}$ on the whole upper half-plane (`BSDNative.subquadratic_growth`). The proof uses `GapDConv1.LFc_summable` at $s=7/4$ and $x^{7/4}e^{-x}\le2$.
- **All-cusp vanishing from the slash law alone.** Given the weight-two slash law at some level $N$ (`SlashLaw E N`), the form vanishes at every cusp (`BSDNative.all_cusps_of_invariance`), with no separate decay hypothesis. This argument replaces an invalid step in the S105 attempt, which inferred $\mathrm{Im}(gz)\ge1$ from $\mathrm{Im}\,z\ge1$; that step fails for $g=S$, which sends $iy$ to $i/y$.
- **Conditional on that slash law**, the package builds an exact native `CuspForm`, equality of every Fourier coefficient with $a_n(E)$ (`BSDNative.native_coeff`), and an entire continuation agreeing with `E.LSeries` on $\mathrm{Re}(s)>3/2$ (`BSDNative.entire_of_slashLaw`). It uses no eigenform premise and no exceptional Euler correction.
- **Finite-generator reduction.** $\Gamma_0(N)$ is finitely generated, so the slash law reduces to finitely many functional identities (`BSDNative.gamma0_finite_generators`, `entire_of_generator_checks`).
- The scoped inventory [`CLAUDE_DEC4_DELTA.json`](evidence/bsd-native-cusp-strike-20261204/CLAUDE_DEC4_DELTA.json) preserves every run: the failed universal frames `FullProofS99`–`S105` and `CowboyFrameR3`–`R20` (each listing `sorryAx` on `Rat_weakBSD_whole`), the clean `CowboyPieces2b` and `CowboyPieces3b`, the `E457Final`/`E761Final` import errors, and the standard-axiom receipts for the four modularity-specification defect theorems.

### Native quadratic base change over $\mathbb Q(\sqrt{-31})$

[`bsd-cm31-native-euler`](evidence/bsd-cm31-native-euler-20261204) (7 modules, 17 endpoints) · [`bsd-cm31-all-good-primes`](evidence/bsd-cm31-all-good-primes-20261204) (14 modules, 36 endpoints) · [`bsd-cm31-global-product`](evidence/bsd-cm31-global-product-20261204) (21 modules, 61 endpoints).

- **Jacobi sums of lifted characters, without Davenport–Hasse.** `BSDLift.jacobi_lift` proves $J_{\mathrm{lift}} = -J^2$ for norm-lifted characters over a quadratic extension. The proof uses complementary square fibres, two explicit coordinate bijections and finite sums.
- **Point counts over quadratic extensions.** `BSDLift.quadratic_point_count` proves
  $$
  \#E(\mathbb F_{q^2}) = (q+1)^2 - (q+1-\#E(\mathbb F_q))^2
  $$
  for $y^2=x^3-n^2x$, every odd finite field and every $n\neq0$, in both the ordinary and supersingular cases.
- **Residue fields at every finite place of every number field.** `BSDLift.residueEquiv` gives the canonical ring equivalence $(\mathcal O_K/v) \simeq \mathrm{ResidueField}(\mathcal O_{K,v})$ between the quotient and the completion's residue field.
- **Good-reduction Euler polynomials at residue characteristic 3.** The short-Weierstrass change-of-model, counting and polynomial lemmas (`BSDExcept.integral_change_short`, `card_point_minimal_short`, `short_good_poly`, `degreeOne_short`) remove the usual $p\ge5$ restriction.
- **No multiplicative reduction for these CM curves.** `BSDExcept.no_mult_cm` rules out multiplicative reduction for $y^2=x^3-n^2x$ directly from $c_4^3 = 1728\,\Delta$.
- **A global product with zero exceptions.** `BSDExcept.native_global_LFunction` proves `EK.LFunction = E.LFunction * Et.LFunction`, a Dirichlet convolution of the actual Mathlib arithmetic functions, at **every** prime, including the bad and ramified set $\{2,3,5,31,521\}$. `BSDExcept.native_global_LSeries` gives the product of $L$-series on $\mathrm{Re}(s)>3/2$.
- **Both continuations discharged.** `BSDExcept.true_native_product_gate` discharges both analytic continuations and the nonzero central value $L(E_{80755},1)\neq0$ of the twist.
- **The rank gate.** `BSDExcept.true_native_rank3_gate` proves, unconditionally, $3 \le$ `Module.finrank ℤ EK.toAffine.Point`. It also builds an actual continuation $L$ of $L(E_{2605}/K,s)$ with $L(1)=0$, and proves $\mathrm{deriv}\,L\,1=0 \iff \mathrm{WeakBSD}(E_{2605})$. *Open:* the vanishing $\mathrm{deriv}\,L\,1 = 0$.

### Complex multiplication and the $\Delta=-31$ class field

[`bsd-cm31-algebraic-models`](evidence/bsd-cm31-algebraic-models-20261204) (8 modules, 26 endpoints) · [`bsd-cm31-integral-j`](evidence/bsd-cm31-integral-j-20261205) (3 modules, 10 endpoints) · [`bsd-cm31-exact-class-field`](evidence/bsd-cm31-exact-class-field-20261205) (9 modules, 29 endpoints).

- **Nonzero discriminant for an arbitrary period lattice.** The Weierstrass ℘ function is surjective, by Liouville (`BSDCM.wp_surj`). The cubic has no double root, by uniqueness for the elliptic ODE (`BSDCM.no_double_root`). Hence the discriminant is nonzero (`BSDCM.disc_ne`).
- **The classical degree-2 modular polynomial**, $\Phi_2(j(L), j(2L)) = 0$, is proved from scratch on true complex Weierstrass invariants (`BSDCM.Phi_two`), with no modular-polynomial premise.
- **Algebraicity from an odd cycle.** Any triangle of complex $j$-values satisfying $\Phi_2$ is algebraic. A transcendental value would embed $\mathbb Q[X]$; specializing the integral closure at $X=0$ forces both neighbours to $54000$, contradicting $\Phi_2(54000,54000)\neq0$ (`BSDCM.triangle_algebraic`).
- **Integrality.** A multiplication-matrix cubic norm identity (`CubicNorm`) and a degree-40 elimination polynomial whose factorization is verified by Lean `ring` (`CMAnnihilator`) give a monic degree-13 polynomial $P_{\mathrm{cm}}\in\mathbb Z[X]$ that annihilates the three actual CM $j$-values. Hence each value is `IsIntegral ℤ` (`BSDCM.actual_CM_integral`, `Pcm_degree`).
- **The exact class polynomial and field.** The three literal conductor-level CM lattice invariants have the irreducible minimal polynomial
  $$
  X^3 + 39491307\,X^2 - 58682638134\,X + 1566028350940383,
  $$
  the classical Hilbert class polynomial of discriminant $-31$ (`BSDClass.actual_minpoly`). The chain runs as follows. An Eisenstein $q$-series comes from genuine lattice sums, with a rational geometric tail bound (`PrincipalQ`, `PrincipalBound`). The principal root is isolated below $-4000000$ (`PrincipalRoot`). Membership is propagated while the large third neighbour is excluded (`Neighbor`). An explicit change of basis reaches all three literal conductor-level lattices (`ActualClass`). Irreducibility is proved mod 2 (`CubicField`). The Vandermonde square is $-31\cdot3503434660075044981^2$ (`ExactField.V_square`). The generated field is $\mathbb Q(j_0,\sqrt{-31})$, of degree exactly six (`DegreeSix`, `BSDClass.exact_source_field`). *Next step:* the class-field reciprocity action on the $E_{2605}$ target CM images.

### The $E_{2605}$ modular parametrization and real cusp descent

[`bsd-e2605-modular-param`](evidence/bsd-e2605-modular-param-20261204) (10 modules, 26 endpoints) · [`bsd-e2605-real-cusp-descent`](evidence/bsd-e2605-real-cusp-descent-20261204) (9 modules, 30 endpoints).

- **An actual bundled cusp form.** `BSDTwist.cusp2605` is a `CuspForm (Gamma0 217152800) 2`, where $217152800 = 32\cdot2605^2$. Its coefficients equal the native Hasse–Weil coefficients of $E_{2605}$ for every $n$ (`cusp_coeff`), and its Mathlib $L$-function is an analytic continuation (`cusp_continuation`). This is an upper level; minimality and newness are not asserted.
- **An affine period law** on $\Gamma_0(2)$, transported to $\Gamma_0(32)$ and then to $\Gamma_0(217152800)$. It is proved by Euclidean descent, with exact multiplier $i^k$ and translation in $\mathbb Z[i]P$ (`GaussianPeriods`, `BasePeriods`, `TwistedPeriods`).
- **A nonconstant modular point map.** `BSDTwist.normalized_nonconstant_map` gives one nonzero normalization for the full $\Gamma_0(217152800)$-invariant complex elliptic point map, proves it nonconstant, and carries the Hecke-7 point trace.
- **Real structure.** A nonzero real period scale exists (`BSDReal.exists_real_scale`). Explicit determinant-one matrices with lower-left entry divisible by $217152800$ certify that complex conjugation fixes CM point 0 and exchanges points 1 and 2 (`CMConjMatrices`). The CM trace and principal CM point have unique real lifts (`RealDescent`).
- **Charts at every cusp.** A holomorphic elliptic logarithm and meromorphic $(X,Y)$ exist at every $\mathrm{SL}_2(\mathbb Z)$-translated rational cusp, with an exact point-map identity (`CuspPrimitiveCore`, `AllCuspPrimitive`, `BSDReal.normalized_real_cusp_map`). *Next step:* arithmetic descent of the map to a morphism of curves over $\mathbb Q$.

### Frobenius, auxiliary primes and Kummer detection

[`bsd-absolute-frobenius-local`](evidence/bsd-absolute-frobenius-local-20261204) (10 modules, 23 endpoints) · [`bsd-auxiliary-prime-full-vector`](evidence/bsd-auxiliary-prime-full-vector-20261204) (10 modules, 23 endpoints).

- **Absolute arithmetic Frobenius for arbitrary Galois extensions.** For every Galois extension $L/\mathbb Q$, possibly infinite, and every prime $P$ of $\mathcal O_L$, `BSDAbsolute.absolute_arithmetic_frobenius` produces an automorphism satisfying all Frobenius congruences at once. The proof uses compactness of the Krull topology and the finite intersection property, with no chosen lifts and no compatibility hypothesis.
- **Prescribed lifts and the residue field.** A prescribed unramified finite Frobenius lifts (`AbsolutePrescribed`). The residue field $\mathcal O_L/P$ is algebraically closed (`BSDAbsolute.residue_algClosed`), with exact localized Frobenius power identities (`BSDAbsolute.localized_frobenius`).
- **$p\equiv11$ (mod 12) read from $E_{2605}[3]$.** The 3-torsion coordinates $(x,y)$ and $(-x,iy)$, together with the two $x^2$ branches, produce $i$ and $\zeta_3$ directly (`BSDCyclo.torsion_controls_i`, `torsion_controls_zeta3`). Complex conjugation then forces $p\equiv3$ (mod 4) and $p\equiv2$ (mod 3), with **no Weil pairing and no Chebotarev** (`TorsionCyclo`, `CycloFrob`).
- **Full-vector Kummer detection for any independent pair.** For any pair of rational points whose mod-3 Kummer classes are independent, there are arbitrarily large primes $p > 2605$ at which one cocycle is nonzero and the other vanishes on the full vector. Both cocycles vanish on the entire inertia subgroup (`BSDCyclo.E2605_any_independent_pair_aux_prime`, `InertiaBridge`, `BSDCyclo.E2605_any_pair_unramified_full_detection`). *Next step:* the global reciprocity and Selmer bound.

### Earlier foundations

| Area | Mathematical results | Sources |
|---|---|---|
| **Elliptic $L$-functions** | Local and global Euler factors, coefficient multiplicativity and recurrences, $\lvert a_n\rvert\le n^2$, convergence and meromorphic-order arguments. | [Strong-BSD tower](solve/strongbsd/tower/Tower.lean) · [Analytic releases](docs/FOUNDATIONAL_RELEASES.md) |
| **Canonical heights and regulators** | Exact Néron–Tate polarization, parallelogram law, Northcott finiteness, height transport, nondegeneracy and $\mathrm{Reg}(E)\ne0$. | [Tower](solve/strongbsd/tower/Tower.lean) · [Height formalizations](docs/FOUNDATIONAL_RELEASES.md) |
| **Real elliptic periods** | Integrability for the real-period differential and nonvanishing of $\Omega_E$. | [Source and receipt](solve/strongbsd/tower/Tower.lean) · [Tower log](solve/strongbsd/tower/Tower.log) |
| **Galois cohomology and Kummer theory** | Continuous degree-one cohomology, cocycle classes, torsion lifts, point-halving, Galois orbits and descent. | [Five Sha modules](solve/strongbsd/sha) · [Receipt index](docs/receipt-index/DIRECT_RELEASES.md) |
| **Elliptic divisibility and scalar multiplication** | Division polynomials, universal multiplication laws and elliptic divisibility sequences used in the descent infrastructure. | [Source provenance and extraction](docs/FIFTH_PASS_2026-12-12.md) |
| **Complex multiplication** | Exact order seven of the ideal class of $(2,\omega)$ for $\omega^2-\omega+18=0$. | [CM−71 arithmetic](docs/FOUNDATIONAL_RELEASES.md) |
| **Rankin–Selberg and symmetric square** | Local factors, global Dirichlet-convolution identities and the Tate-prime half-residue development. | [Foundational register](docs/FOUNDATIONAL_RELEASES.md) |
| **Congruent-number arithmetic** | A general 2-adic doubling law, an infinite-order criterion for $(-4,6)$ on $y^2=x^3-25x$, and a finitely generated abelian-group descent bound. | [Valuation and descent mathematics](docs/CONGRUENT_NUMBER_VALUATION_RESEARCH.md) |

**Selected exact identities**

$$
(2,\omega)^7=(\omega+10),\qquad \omega^2-\omega+18=0
$$

$$
L(E/\mathbb Q(\sqrt{-31}),s)=L(E/\mathbb Q,s)\,L(E^{(-31)}/\mathbb Q,s)
$$

$$
\theta E_4=\frac{E_2E_4-E_6}{3},\qquad j(z)=\frac{(h+256)^3}{h^2},\qquad B^{12}h^3=g_2^{12}(h+64)^6
$$

[Sixteen theorem signatures in Lean](docs/SELECTED_THEOREMS.md) · [Earlier formal releases](docs/FOUNDATIONAL_RELEASES.md) · [Complete release-level receipt index](docs/receipt-index/DIRECT_RELEASES.md)

## Research packages

Every package contains its Lean sources, a per-module compiler log with transitive `#print axioms` output, a replay script, and SHA-256 manifests. "Endpoints" counts the distinct declarations with an axiom receipt in the package logs. Every one of those receipts lists only `propext`, `Classical.choice` and `Quot.sound`.

| Package | Modules | Endpoints | Headline theorem | Next open step |
|---|---:|---:|---|---|
| [`bsd-e34-central-strike-20261203`](evidence/bsd-e34-central-strike-20261203) | 5 | 17 | `E34Lower.analytic_rank_ge_two` | Closed by the full-close package |
| [`bsd-e34-full-close-20261203`](evidence/bsd-e34-full-close-20261203) | 80 | 115 | `E34Cert.actual_E34_weakBSD` | None: weak BSD for $E_{34}$ is closed |
| [`bsd-native-cusp-strike-20261204`](evidence/bsd-native-cusp-strike-20261204) | 4 | 13 | `BSDNative.subquadratic_growth`, `entire_of_slashLaw` | The native slash law at an explicit level |
| [`bsd-cm31-native-euler-20261204`](evidence/bsd-cm31-native-euler-20261204) | 7 | 17 | Inert local factor $(1+pX)^2$ for $p\equiv11$ (mod 372) | Extended by the all-good-primes package |
| [`bsd-cm31-all-good-primes-20261204`](evidence/bsd-cm31-all-good-primes-20261204) | 14 | 36 | `BSDLift.all_good_native`, `jacobi_lift` | Extended by the global-product package |
| [`bsd-cm31-global-product-20261204`](evidence/bsd-cm31-global-product-20261204) | 21 | 61 | `BSDExcept.native_global_LFunction`, `true_native_rank3_gate` | $\mathrm{deriv}\,L\,1 = 0$ for $E_{2605}/K$ |
| [`bsd-cm31-algebraic-models-20261204`](evidence/bsd-cm31-algebraic-models-20261204) | 8 | 26 | `BSDCM.all_actual_CM_j_algebraic`, `Phi_two` | Algebraicity of the target CM images |
| [`bsd-cm31-integral-j-20261205`](evidence/bsd-cm31-integral-j-20261205) | 3 | 10 | `BSDCM.actual_CM_integral` | Minimal class polynomial (done in the next package) |
| [`bsd-cm31-exact-class-field-20261205`](evidence/bsd-cm31-exact-class-field-20261205) | 9 | 29 | `BSDClass.actual_minpoly`, `exact_source_field` | Class-field reciprocity on the target points |
| [`bsd-e2605-modular-param-20261204`](evidence/bsd-e2605-modular-param-20261204) | 10 | 26 | `BSDTwist.cusp2605`, `normalized_nonconstant_map` | Arithmetic descent of the point map |
| [`bsd-e2605-real-cusp-descent-20261204`](evidence/bsd-e2605-real-cusp-descent-20261204) | 9 | 30 | `BSDReal.normalized_real_cusp_map` | Algebraic morphism over $\mathbb Q$ |
| [`bsd-e2605-eta-arithmetic-map-20261205`](evidence/bsd-e2605-eta-arithmetic-map-20261205) | 13 | 33 | `BSDArith.algebraic_primitive`, `actual_CM_primitive` | Descent of the full twisted Heegner trace |
| [`bsd-absolute-frobenius-local-20261204`](evidence/bsd-absolute-frobenius-local-20261204) | 10 | 23 | `BSDAbsolute.absolute_arithmetic_frobenius` | Global reciprocity and Selmer bound |
| [`bsd-auxiliary-prime-full-vector-20261204`](evidence/bsd-auxiliary-prime-full-vector-20261204) | 10 | 23 | `BSDCyclo.E2605_any_pair_unramified_full_detection` | Gross–Zagier and Kolyvagin link |
| **Total** | **203** | **459** | | |

## Unrestricted strong BSD

The universal research target is the **full strong Birch and Swinnerton-Dyer conjecture for every elliptic curve over $\mathbb Q$**:

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E := by
```

This statement includes the analytic/algebraic rank equality, finiteness of the Tate–Shafarevich group and the full leading-coefficient formula

$$
\lim_{s\to1}\frac{L(E,s)}{(s-1)^r}
=\frac{\Omega_E\,\mathrm{Reg}(E)\,\lvert\text{Ш}(E)\rvert\,\prod_p c_p}
{\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}.
$$

The strong-BSD library develops the analytic and arithmetic constituents: elliptic $L$-function bounds, canonical heights, regulator and period theory, continuous Galois cohomology, Kummer theory, prime-torsion arguments, cocycle kernel fields, ramification and discriminant control.

The universal theorem is an **active proof development**. The best whole-proof file, `TB15_285R1_fullBSD_Q.lean`, has 2,386 lines and no `sorry`, `admit` or added axiom. The kernel reports five remaining errors. The two that carry the real BSD content are order = rank and the leading-coefficient identity. All 608 whole-proof generations are archived with their kernel logs.

[Strong-BSD tower](solve/strongbsd/tower/Tower.lean) · [Cohomology and Kummer modules](solve/strongbsd/sha) · [Universal proof source](solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.lean) · [608-generation proof archive](solve/strongbsd/fullbsd-20261212) · [Proof-state record](solve/strongbsd/fullbsd-20261212/STATE.md)

## Proofs and reproducibility

This is a source-backed mathematical archive. Each completed theorem's compiler receipt records its transitive axiom dependencies, and the final outputs list only

```text
[propext, Classical.choice, Quot.sound]
```

**Pinned environment**

| Component | Version |
|---|---|
| Lean | `4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| FormalConjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

**What each research package contains.** `SOURCE_SHA256SUMS` covers the local Lean sources and launchers. `PEER_SHA256SUMS` pins the compiled peer dependencies; for the E34 packages these hashes are in `MANIFEST.json`. `REPLAY.sh` or `replay.sh` rebuilds the package in dependency order. `REPLAY.full.log` records build completion, and each module has its own `.log` with transitive `#print axioms` output. Finite checks use `decide` and `decide +kernel`; there is no `native_decide`.

**The replay boundary.** Each package's local source modules were freshly compiled against SHA-256-pinned, prebuilt peer `.olean` files. This is **not yet** a single cold rebuild of the whole transitive estate from `Init`. Because `#print axioms` is transitive, the axiom receipts do cover the peer modules. An auditor who wants to rebuild the peers from source should start with the direct peer imports of the E34 proof, which are hash-pinned in the [central-strike manifest](evidence/bsd-e34-central-strike-20261203/MANIFEST.json):

- `E34ActualHasseWeilAnalyticContinuation`, `E34AllHasseWeilCoeff` (native coefficients and entire continuation)
- `E34GenuineComplexFarey`, `E34Genuine136BirchTwist` (conductor-136 Farey data and Birch twist)
- `E34ExactAlgebraicAnalyticCurveBridge` (model bridge to the algebraic rank-two theorem)
- `FrozenR2Fam`, `FearlessMomentClose` (eta, cusp-boundary and moment infrastructure)

The tower can be invoked in the corresponding pinned workspace with:

```sh
lake env lean solve/strongbsd/tower/Tower.lean
```

| Read next | What it contains |
|---|---|
| [Curve proofs and receipts](docs/CURVE_RECEIPTS.md) | All 21 curve closures, exact final declarations and direct compiler evidence |
| [Selected mathematical theorems](docs/SELECTED_THEOREMS.md) | Sixteen complete theorem headers with source-line and receipt links |
| [Research atlas](docs/RESEARCH_ATLAS.md) | The fourteen research packages, with analytic and algebraic foundations |
| [Foundational release register](docs/FOUNDATIONAL_RELEASES.md) | Canonical heights, Galois/Kummer arithmetic, CM and Rankin–Selberg |
| [Theorem and receipt index](docs/receipt-index/README.md) | Searchable historical names, axiom reports and original file locators |
| [Strong-BSD proof archive](solve/strongbsd/fullbsd-20261212) | Full unrestricted target, proof generations, build evidence and state |
| [Research history](docs/HISTORICAL_README_2026-12-11.md) | Original comprehensive record, source provenance and detailed campaign history |

The [historical corpus index](stage1/2026-12-02/index/PASS1_SUMMARY.json), [master source reconciliation](stage2/2026-12-03/MASTER_ESTATE_SYNTHESIS.md) and [repository manifests](DATA-MANIFEST.json) preserve the larger research history: 914 campaign groups, source hashes and proof records. The original theorem counter reports **135 named weak-BSD statements** across that historical estate, including development variants.

## Credits and provenance

**Jared Wilder** directs the research and the formal BSD program. The proofs were engineered with several AI agents (GPT and Claude models) working on shared Lean machines. Each package README names which agent's earlier modules it builds on. Work reused across packages includes:

- **Claude modules:** `CountJoin.lean`, reused as `CountJoinSafe` (minimal models); `GapDConv1` (absolute convergence and Hasse bounds); `FrozenR2Fam` (eta products, cusp boundaries, modular multipliers, the genuine $g_2$ and translation formulas); and the `lawG_all` Euclidean period descent, adapted in `GaussianPeriods`.
- **GPT modules:** the native Hasse–Weil coefficients, the primitive Gauss twist, entire continuation, native Fourier and period work, and the unconditional rank-two descent.
- **CslibFrontier:** character sums and Hasse point counts, used in the CM31 Euler-factor packages.
- **Mathlib:** finite and infinite Galois theory, Frobenius, modular forms and analysis. Private $q$-series helper lemmas from the pinned `Mathlib/NumberTheory/ModularForms/QExpansion.lean` are adapted in `Ramanujan.lean`.
- **Upstream elliptic-curve work:** Michael Stoll's formal Mordell–Weil development, which the Mordell–Weil rank arguments use. David Kurniadi Angdinata's elliptic divisibility sequences (Mathlib PR 13782, Apache-2.0). Mathlib PR 41197 (universal scalar multiplication).

Classical theorems formalized here are credited to their discoverers; the formal proofs are this program's contribution. The package sources keep these attributions in their headers.

## Citing this work

The repository ships a [`CITATION.cff`](CITATION.cff), so GitHub's "Cite this repository" button gives APA and BibTeX. BibTeX:

```bibtex
@software{Wilder_BSD_2026,
  author  = {Wilder, Jared},
  title   = {Birch and Swinnerton-Dyer: kernel-checked weak BSD at analytic rank two,
             arithmetic-geometry library and strong-BSD program in Lean 4},
  year    = {2026},
  month   = dec,
  url     = {https://github.com/jaredwilder/weak-bsd-analytic-rank-two},
  note    = {21 unconditional curve-specific weak-BSD theorems, including six congruent-number
             curves of analytic rank two; Lean 4.33.1, Mathlib 0df444a3, FormalConjectures 9097e2f9}
}
```
