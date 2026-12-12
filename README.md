# Birch and Swinnerton-Dyer

**Jared Wilder · Formal arithmetic geometry · Lean 4**

![Birch and Swinnerton-Dyer research program](docs/bsd-overview.svg)

A formal mathematics program pursuing the Birch and Swinnerton-Dyer conjecture through explicit elliptic curves, exact analytic certificates, reusable arithmetic geometry and an unrestricted strong-BSD development. This repository brings together Lean proofs, original compiler receipts, computational certificates and the mathematical constructions behind them.

| **21** | **6** | **549** | **11,432** |
|:---:|:---:|:---:|:---:|
| Weak-BSD curve theorems | Analytic-rank-two curves | Named declarations in the direct release receipt index | Distinct names with standard-axiom receipts in the wider historical mathematics estate |
| [All curve receipts](docs/CURVE_RECEIPTS.md) | [Rank-two proofs](#analytic-rank-two) | [Source and receipt index](docs/receipt-index/DIRECT_RELEASES.md) | [Historical theorem index](docs/receipt-index/README.md) |

The curve results have archived Lean compiler outputs reporting only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The 11,432-name count covers the broader historical mathematics corpus, including work outside BSD; it is not presented as a count of BSD-specific results.

**Explore:** [Curve theorems](#curve-specific-weak-bsd) · [General theorems](#general-theorems) · [Exact certificates](#exact-analytic-certificates) · [Mathematical library](#mathematical-library) · [Strong BSD](#unrestricted-strong-bsd) · [Proof archive](#proofs-and-reproducibility)

## Curve-specific weak BSD

For an elliptic curve `E` over \(\mathbb Q\), the formal weak-BSD result establishes meromorphic continuation of the Hasse–Weil \(L\)-function and

\[
\boxed{\operatorname{ord}_{s=1}L(E,s)=\operatorname{rank}E(\mathbb Q).}
\]

The repository records **21 unconditional curve-specific closures** across analytic ranks zero, one and two. Every curve has a source-and-receipt entry in the [complete proof register](docs/CURVE_RECEIPTS.md).

### Analytic rank two

For the congruent-number family \(E_n:y^2=x^3-n^2x\), six final Lean theorems establish analytic and algebraic rank exactly two.

| \(n\) | Final theorem | Lean proof | Original compiler receipt |
|---:|---|---|---|
| **34** | `E34Cert.actual_E34_weakBSD` | [E34FullClose.lean](evidence/bsd-e34-full-close-20261203/E34FullClose.lean) | [Final replay](evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) |
| **41** | `E41_weakBSD_final` | [E41Final6.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Axiom report](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) |
| **137** | `E137_weakBSD_final` | [E137Final_c.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Compilation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) |
| **257** | `E257_weakBSD_final` | [E257Final.lean](solve/gapiso/rank2final/E257Final.lean) | [Compilation](solve/gapiso/rank2final/E257Final.log) |
| **313** | `E313_weakBSD_final` | [E313Final.lean](solve/gapiso/rank2final/E313Final.lean) | [Compilation](solve/gapiso/rank2final/E313Final.log) |
| **353** | `E353_weakBSD_final` | [E353Final.lean](solve/gapiso/rank2final/E353Final.lean) | [Compilation](solve/gapiso/rank2final/E353Final.log) |

**The E34 certificate.** The proof for \(y^2=x^3-1156x\) uses 300 certified Hasse–Weil coefficients, 22 quadrature nodes and 21 signed panels to establish a positive second half-Mellin moment, with a bound of \(6821/100\). Together with the central vanishing and the rank argument, this gives analytic order exactly two. [Full 80-module proof package](evidence/bsd-e34-full-close-20261203) · [Exact certificate](evidence/bsd-e34-full-close-20261203/certificate.json) · [Original build](evidence/bsd-e34-full-close-20261203/receipts/fullclose.log).

### Analytic rank one

| Curve parameter \(n\) | Theorem(s) | Proof and receipt |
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
| Four curves in **32a** | `W32_weakBSD`, `E32_weakBSD`, `W33_weakBSD`, `W34_weakBSD` | [Proof register](docs/CURVE_RECEIPTS.md#the-36a-class) · [32a1 compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.out) |
| Four curves in **36a** | `class36_weakBSD` (four-curve conjunction) | [Class proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) · [Compiler output](docs/receipts/36a/class36_close2.log) |
| \(E_3:y^2=x^3-9x\) | `E9_weakBSD_v4` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.log) |

The [curve register](docs/CURVE_RECEIPTS.md) links all four individual 32a proofs, the independent C27/C36 developments, and the complete 36a evidence without double-counting curves.

## General theorems

The curve closures sit inside a wider library of formal statements, many formulated for entire classes of curves rather than individual examples.

| Proof engine | Scope |
|---|---|
| **Arbitrary-rank descent** | `weakBSD_rank_of_descent` turns analytic order, rational 2-torsion and an exact descent quotient bound into weak BSD for arbitrary rank. |
| **Rank-two bridge** | `weakBSD_rank_two_of_bridge_descent` connects central vanishing, second-derivative nonvanishing and algebraic descent to exact rank two. |
| **Modularity and transfer** | `weakBSD_of_cuspForm`, `weakBSD_transfer`, `weakBSD_E32_of_minimal` and isogeny-class transfer principles. |
| **Universal reduction** | `Rat_weakBSD_of_modularity1_rank` reduces weak BSD for general elliptic curves over \(\mathbb Q\) to its stated period-one modularity and rank-equality inputs. [Proof source](solve/gapiso/whole/FullProofS105.lean). |
| **Exact rank** | Algebraic rank-two proofs for \(n=34,41,137,257,313,353,457,761\), and additional rank-zero congruent-number cases \(n=11,19,43,59,67\). |
| **Modular specification** | Formal analysis of the period-normalization defect in a pinned modularity specification, with a corrected period-one formulation. [Source](solve/gapiso/whole/FullProofS105.lean). |

[Selected theorem signatures](docs/SELECTED_THEOREMS.md) · [Universal weak-BSD development](solve/gapiso/whole) · [Full mathematical atlas](docs/RESEARCH_ATLAS.md)

## Exact analytic certificates

The rank-two approach combines weight-two modular forms, eta products, theta identities, quadratic twists, rational-cusp sums, integer linear algebra, Mellin integrals and 2-descent. The analytic-rank certificates are exact objects, with numerical experiments separately recorded.

For the 48-coset modular-symbol calculation, the **48 × 96 integer relation matrix** has rank 39 and 39 unit Smith factors. Thus

\[
\mathbb Z^{48}/\operatorname{im}(A)\cong\mathbb Z^9.
\]

| Computation | Recorded agreement | Evidence |
|---|---:|---|
| Prime-family Farey certificate versus PARI rank-two results | **37/37** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweep_run.log) |
| Odd squarefree curves below 1000, certificate versus PARI rank classification | **403/403** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweepK_run.log) |
| Rank-zero obstruction against Tunnell expressions | **62/62** | [Original computation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/tunnell400.log) |

The formal certificates, coefficient identities and original experiment code are preserved in [Farey arithmetic](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41), [theta-series formalization](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/F32Theta.lean) and the [exact arithmetic ledger](stage2/2026-12-02/PASS4_LEDGER_AND_NOVELTY.md).

## Mathematical library

The research program has produced a substantial collection of formal arithmetic geometry, algebraic number theory and analysis independent of its final BSD targets.

| Area | Mathematical results | Sources |
|---|---|---|
| **Elliptic \(L\)-functions** | Local and global Euler factors, coefficient multiplicativity and recurrences, \(\lvert a_n\rvert\le n^2\), convergence and meromorphic-order arguments. | [Strong-BSD tower](solve/strongbsd/tower/Tower.lean) · [Analytic releases](docs/FOUNDATIONAL_RELEASES.md) |
| **Canonical heights and regulators** | Exact Néron–Tate polarization, parallelogram law, Northcott finiteness, height transport, nondegeneracy and \(\operatorname{Reg}(E)\ne0\). | [Tower](solve/strongbsd/tower/Tower.lean) · [Height formalizations](docs/FOUNDATIONAL_RELEASES.md) |
| **Real elliptic periods** | Integrability for the real-period differential and nonvanishing of \(\Omega_E\). | [Source and receipt](solve/strongbsd/tower/Tower.lean) · [Tower log](solve/strongbsd/tower/Tower.log) |
| **Galois cohomology and Kummer theory** | Continuous degree-one cohomology, cocycle classes, torsion lifts, point-halving, Galois orbits and descent. | [Five Sha modules](solve/strongbsd/sha) · [Receipt index](docs/receipt-index/DIRECT_RELEASES.md) |
| **Elliptic divisibility and scalar multiplication** | Division polynomials, universal multiplication laws and elliptic divisibility sequences used in the descent infrastructure. Upstream PRs 13782 and 41197 are credited. | [Source provenance and extraction](docs/FIFTH_PASS_2026-12-12.md) |
| **Frobenius and auxiliary primes** | Absolute arithmetic Frobenius in Galois extensions and arbitrary independent-pair Kummer separation at auxiliary primes. | [Frobenius release](evidence/bsd-absolute-frobenius-local-20261204) · [Auxiliary prime theorem](evidence/bsd-auxiliary-prime-full-vector-20261204) |
| **Native quadratic base change** | Local Euler-factor identities and the global \(L\)-function product over \(\mathbb Q(\sqrt{-31})\). | [Global-product proof](evidence/bsd-cm31-global-product-20261204) |
| **Complex multiplication and class fields** | Exact order seven of the ideal class of \((2,\omega)\) for \(\omega^2-\omega+18=0\); a CM cubic minimal polynomial and degree-six generated field for discriminant \(-31\). | [CM−71 arithmetic](docs/FOUNDATIONAL_RELEASES.md) · [Exact CM field](evidence/bsd-cm31-exact-class-field-20261205) |
| **Modular parametrization** | Native weight-two cusp forms, nonconstant normalized elliptic point maps, real CM traces and rational-cusp charts. | [Modular map](evidence/bsd-e2605-modular-param-20261204) · [Real cusp descent](evidence/bsd-e2605-real-cusp-descent-20261204) |
| **Rankin–Selberg and symmetric square** | Local factors, global Dirichlet-convolution identities and the Tate-prime half-residue development. | [Foundational register](docs/FOUNDATIONAL_RELEASES.md) |
| **Congruent-number arithmetic** | General 2-adic doubling law, infinite-order criterion for \((-4,6)\) on \(y^2=x^3-25x\), and a finitely generated abelian-group descent bound. | [Valuation and descent mathematics](docs/CONGRUENT_NUMBER_VALUATION_RESEARCH.md) |

There are also complete formal developments of eta-product transformation laws, native analytic continuation from cusp conditions, algebraic CM primitives and number-field discriminant estimates. The [research atlas](docs/RESEARCH_ATLAS.md) presents each release with its original Lean source and compiler record.

**Selected exact identities**

\[
(2,\omega)^7=(\omega+10),\qquad \omega^2-\omega+18=0
\]

\[
L(E/\mathbb Q(\sqrt{-31}),s)=L(E/\mathbb Q,s)\,L(E^{\mathrm{twist}}/\mathbb Q,s)
\]

[Sixteen theorem signatures in Lean](docs/SELECTED_THEOREMS.md) · [Earlier formal releases](docs/FOUNDATIONAL_RELEASES.md) · [Complete release-level receipt index](docs/receipt-index/DIRECT_RELEASES.md)

## Unrestricted strong BSD

The universal research target is the **full strong Birch and Swinnerton-Dyer conjecture for every elliptic curve over \(\mathbb Q\)**:

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E := by
```

This statement includes the analytic/algebraic rank equality, finiteness of the Tate–Shafarevich group and the full leading-coefficient formula

\[
\lim_{s\to1}\frac{L(E,s)}{(s-1)^r}
=\frac{\Omega_E\operatorname{Reg}(E)\,|\Sha(E)|\prod_p c_p}
{|E(\mathbb Q)_{\mathrm{tors}}|^2}.
\]

The strong-BSD library develops the analytic and arithmetic constituents: elliptic \(L\)-function bounds, canonical heights, regulator and period theory, continuous Galois cohomology, Kummer theory, prime-torsion arguments, cocycle kernel fields, ramification and discriminant control.

The universal theorem remains an **active proof development**. Its unrestricted statement is retained in the source; the completed subordinate theorems have independent source and compiler records.

[Strong-BSD tower](solve/strongbsd/tower/Tower.lean) · [Cohomology and Kummer modules](solve/strongbsd/sha) · [Universal proof source](solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.lean) · [608-generation proof archive](solve/strongbsd/fullbsd-20261212) · [Proof-state record](solve/strongbsd/fullbsd-20261212/STATE.md)

## Proofs and reproducibility

This is a source-backed mathematical archive. A completed theorem's archived compiler receipt records its transitive axiom dependencies; representative final outputs list

```text
[propext, Classical.choice, Quot.sound]
```

The historical environment uses **Lean 4.33.1**, pinned FormalConjectures dependencies and the formal Mordell–Weil work of Michael Stoll. Individual release directories include sources, compiler outputs, certificates and build instructions. The tower can be invoked in the corresponding pinned workspace with:

```sh
lake env lean solve/strongbsd/tower/Tower.lean
```

| Read next | What it contains |
|---|---|
| [Curve proofs and receipts](docs/CURVE_RECEIPTS.md) | All 21 curve closures, exact final declarations and direct compiler evidence |
| [Selected mathematical theorems](docs/SELECTED_THEOREMS.md) | Sixteen complete theorem headers with source-line and receipt links |
| [Research atlas](docs/RESEARCH_ATLAS.md) | Fourteen further research packages, analytic and algebraic foundations |
| [Foundational release register](docs/FOUNDATIONAL_RELEASES.md) | Canonical heights, Galois/Kummer arithmetic, CM and Rankin–Selberg |
| [Theorem and receipt index](docs/receipt-index/README.md) | Searchable historical names, axiom reports and original file locators |
| [Strong-BSD proof archive](solve/strongbsd/fullbsd-20261212) | Full unrestricted target, proof generations, build evidence and state |
| [Research history](docs/HISTORICAL_README_2026-12-11.md) | Original comprehensive record, source provenance and detailed campaign history |

The [historical corpus index](stage1/2026-12-02/index/PASS1_SUMMARY.json), [master source reconciliation](stage2/2026-12-03/MASTER_ESTATE_SYNTHESIS.md) and [repository manifests](DATA-MANIFEST.json) preserve the larger research history: 914 campaign groups, source hashes and proof records. The original theorem counter reports **135 named weak-BSD statements** across that historical estate, including development variants.

---

**Jared Wilder** — research direction and formal BSD program. Developed using Lean 4, Mathlib and AI-assisted proof engineering. Sources preserve mathematical provenance, including work attributed to upstream authors and imported libraries.
