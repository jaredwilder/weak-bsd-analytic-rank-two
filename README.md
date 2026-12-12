# Birch and Swinnerton-Dyer

**Jared Wilder · Formal arithmetic geometry · Lean 4**

![BSD research program — weak BSD, rank two and the strong BSD tower](docs/bsd-overview.svg)

A research program to formalize the Birch and Swinnerton-Dyer conjecture over the rationals, from explicit elliptic curves and exact analytic-rank certificates to the unrestricted strong conjecture. The repository brings together the mathematical results, source code, kernel receipts, computational certificates and full development history.

| **11,432** | **20** | **5** | **135** |
|:---:|:---:|:---:|:---:|
| recorded distinct standard-axiom declarations | unconditional weak BSD curve closures | analytic-rank-two closures | weak BSD declarations |
| [Theorem counter](oracle/evidence/lts-arena-20261128/weakbsd/solve/count_clean_theorems.log) | [Curve proofs](#weak-bsd--twenty-curves) | [Rank-two receipts](#rank-two) | [Corpus inventory](stage1/2026-12-02/index/PASS1_SUMMARY.json) |

**Research record:** November 28 – December 12, 2026. The historical weak-BSD count is preserved separately from the later strong-BSD session inventory.

[Weak BSD](#weak-bsd--twenty-curves) · [General theorems](#general-theorems) · [Certificate engine](#exact-certification) · [Strong BSD](#strong-bsd--the-universal-target) · [Research archive](#research-archive) · [Replay](#replay)

## Weak BSD — twenty curves

For an elliptic curve $E/\mathbb{Q}$, the formal statement establishes meromorphic continuation of the Hasse–Weil L-function and the equality

$$\operatorname{ord}_{s=1} L(E,s)=\operatorname{rank}_{\mathbb{Z}} E(\mathbb{Q}).$$

The twenty curve closures cover ranks 0, 1 and 2, including two complete isogeny classes. Their final theorem statements have no additional mathematical hypotheses and their recorded axiom dependencies are the three standard Lean foundations.

### Rank two

For $E_n: y^2=x^3-n^2x$, the following five final theorems establish analytic and algebraic rank two. The proof and compiler output for each are linked directly.

| $n$ | Final theorem | Lean source | Kernel receipt |
|---:|---|---|---|
| 41 | `E41_weakBSD_final` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Axioms](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) |
| 137 | `E137_weakBSD_final` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Clean · 32 s](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) |
| 257 | `E257_weakBSD_final` | [Proof](solve/gapiso/rank2final/E257Final.lean) | [Clean · 39 s](solve/gapiso/rank2final/E257Final.log) |
| 313 | `E313_weakBSD_final` | [Proof](solve/gapiso/rank2final/E313Final.lean) | [Clean · 43 s](solve/gapiso/rank2final/E313Final.log) |
| 353 | `E353_weakBSD_final` | [Proof](solve/gapiso/rank2final/E353Final.lean) | [Clean · 48 s](solve/gapiso/rank2final/E353Final.log) |

Each receipt prints `[propext, Classical.choice, Quot.sound]` for the final declaration. The E137, E257 and E313 proofs also have historical replay records. The remaining rank-two work includes the E34 native close reported in PR #8, and the E457/E761 final files and Farey certificates; their full replay statuses are tracked in the [historical record](docs/HISTORICAL_README_2026-12-11.md).

### Rank one

| Curve $E_n$ | Final theorem | Source / receipt |
|---:|---|---|
| 5 | `E5_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) · [Kernel output](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) |
| 13 | `E13_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean.out) |
| 29, 37 | `E29_weakBSD`, `E37_weakBSD` | [Proofs](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937_result.log) |
| 53, 61 | `E53_weakBSD`, `E61_weakBSD` | [Proofs](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361_result.log) |

These are all primes congruent to 5 modulo 8 below 65. The E5 source alone contains 14,107 lines and 851 indexed theorem/lemma declarations, with 65 distinct standard-axiom reports in its final compiler output, including the final E5 and E32 weak-BSD declarations.

### Rank zero

| Curve or class | Final theorem | Source |
|---|---|---|
| 32a1 | `W32_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.out) |
| 32a2 | `E32_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/s7t4_E32_weakBSD_CLEAN.lean) · [E5 compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) |
| 32a3 | `W33_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a3_weakBSD_CLEAN.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a3_weakBSD_CLEAN.out) |
| 32a4 | `W34_weakBSD` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a4_weakBSD_CLEAN.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a4_weakBSD_CLEAN.out) |
| 36a, all four curves | `class36_weakBSD` | [Class proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) |
| $y^2=x^3-27$ (also in 36a) | `C27_weakBSD` | [Separate proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/c27_weakBSD_CLEAN.lean) |
| $y^2=x^3-9x$ | `E9_weakBSD_v4` | [Proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.lean) · [Output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.log) |

The two complete isogeny classes contribute eight distinct curves; the congruent-number curve $E_3$ contributes the ninth. The separate C27 proof is counted once in the twenty-curve total.

## General theorems

The curve closures are built on formal results with much wider mathematical scope.

| Development | Mathematical content |
|---|---|
| Arbitrary-rank descent | `weakBSD_rank_of_descent`: analytic order $r$, rank at least $r$, full rational 2-torsion and $\#E/2E\leq 4\cdot2^r$ imply weak BSD. |
| Rank-two bridge | `weakBSD_rank_two_of_bridge_descent`: symmetric completed L-function, central vanishing, nonzero second derivative, and the corresponding descent bounds give weak BSD. |
| Modular route | `weakBSD_of_cuspForm`, `weakBSD_of_cusp_coeff`, arbitrary-level eta-product transformation laws, and explicit local Euler-factor matching. |
| Transfer and isogeny | `weakBSD_transfer`, `weakBSD_E32_of_minimal`, `weakBSD_of_C36_class`, and the other transfer results in the archive. |
| Exact algebraic rank | Eight rank-two curves ($n=34,41,137,257,313,353,457,761$); five additional rank-zero congruent-number curves ($n=11,19,43,59,67$). [Rank-two sources](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/rankfam) · [Rank-zero sources](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/rank0fam) |
| Universal weak-BSD reduction | `Rat_weakBSD_of_modularity1_rank` for every elliptic curve over $\mathbb Q$, with period-1 modularity and rank equality as inputs. [Source](solve/gapiso/whole/FullProofS105.lean) · [Axiom report](solve/gapiso/whole/FullProofS105.log) |
| Formal specification correction | `fc_eigen_false`, `fc_level_one_false`, `fc_modularity_false`, and `fc_route_collapses`: a proof of the normalization defect in the pinned FormalConjectures modularity statement, and a period-1 formulation. [Source](solve/gapiso/whole/FullProofS105.lean) |

The universal reduction's declaration-level report lists only the standard axioms; its containing whole-proof file retains separate open branches. The full development and exact hypotheses are preserved in the [historical research record](docs/HISTORICAL_README_2026-12-11.md).

## Exact certification

The rank-two construction connects modular forms, theta identities, quadratic twists, rational-cusp periods, integer Farey certificates, Mellin moments and explicit 2-descent.

1. Establish modularity and the period law for $f_{32}=\eta(4z)^2\eta(8z)^2$.
2. Prove the Jacobi–Gauss identities and identify the theta series with the elliptic L-function coefficients.
3. Express the central value of a quadratic twist as a character-weighted rational-cusp sum.
4. Certify the sum's exact vanishing using integer relations on the 48 cosets of $\Gamma_0(32)$.
5. Establish order exactly two from the functional equation and a positive lower bound on the second Mellin moment.
6. Establish algebraic rank exactly two from two independent rational points, a 2-descent bound and Mordell–Weil.

| Computational experiment | Observed agreement | Original record |
|---|---:|---|
| Primes $p\equiv1\pmod8$, $p<1000$; Farey certificate versus PARI rank two | **37/37** | [Sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweep_run.log) |
| Odd squarefree $n<1000$; certificate versus central vanishing inferred from PARI rank | **403/403** | [Sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweepK_run.log) |
| Rank-zero obstruction versus Tunnell expression on two fixed directions, $n<400$ | **62/62** | [Test](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/tunnell400.log) |

In the 403-curve sweep, 239 certificates were found (205 rank one and 34 rank two in PARI), with 164 obstructions (all rank zero in PARI). These are measured computational results. The seven Farey instances formalized in Lean are indexed under [fareylink](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/fareylink).

[Certificate source and experiments](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41) · [Theta series](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/F32Theta.lean) · [Q-expansion](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/F32QExp.lean) · [Detailed method and novelty review](stage2/2026-12-02/DEEP_ESTATE_NOVELTY_REVIEW.md)

## Strong BSD — the universal target

The strong-BSD campaign fixes the full statement for **every** elliptic curve over $\mathbb Q$:

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E := by
```

Its mathematical target includes rank equality, finiteness of the Tate–Shafarevich group, and the exact leading coefficient formula

$$
\lim_{s\to1}\frac{L(E,s)}{(s-1)^r}
=\frac{\Omega_E\operatorname{Reg}(E)\,|\Sha(E)|\prod_p c_p}
{|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$

### Completed arithmetic and analytic tower

[Source](solve/strongbsd/tower/Tower.lean) · [Compiler receipt](solve/strongbsd/tower/Tower.log) · [Mathematical exposition](solve/strongbsd/TOWER.md)

| Formal development | Result |
|---|---|
| Strong-BSD target and proved Mordell–Weil dependency | Standard-axiom definitions of the full target and BSD quotient, using Michael Stoll's formal Mordell–Weil development. |
| Euler factors and L-functions | Multiplicativity, local recurrence at good and bad primes, global coefficient bound $\lvert a_n\rvert\le n^2$, absolute convergence for $\Re s>3$. |
| Meromorphic order | Every meromorphic continuation of the elliptic L-function has finite order at $s=1$. |
| Canonical height | Existence, bounded difference from naive height, exact parallelogram law, quadratic scaling, and height-zero implies torsion. |
| Néron–Tate pairing | Symmetric bilinearity and the Gram quadratic form on the Mordell–Weil lattice. |
| Regulator | $\operatorname{Reg}(E)\ne0$ for every elliptic curve over $\mathbb Q$, via lattice rounding and Northcott finiteness. |
| Real period | Integrability of the real-period integrand and $\Omega_E\ne0$ for every elliptic curve over $\mathbb Q$. |
| Rational torsion | Finiteness of $E(\mathbb Q)_{\mathrm{tors}}$. |
| Continuous Galois cohomology | Degree-one cocycles, continuous crossed homomorphisms, and the identification of coboundaries with principal cocycles. [Source](solve/strongbsd/sha/ShaH1.lean) · [Receipt](solve/strongbsd/sha/ShaH1.log) |

The tower has 62 archived standard-axiom declarations with zero errors. The December 12 session extends this into the all-prime descent, with dedicated developments for cohomology classes, torsion lifts, Kummer theory, scalar multiplication and Galois orbits.

### December 12 — all-prime descent

| Development | Session inventory |
|---|---|
| Continuous cohomology and Kummer theory | Five modules, 638 lines, including 29 individually axiom-reported declarations. |
| Division polynomials and elliptic multiplication | Five integrated modules, 2,295 lines and 257 theorem/lemma declarations, with clean compiler receipts. Upstream PRs 13782 and 41197 are credited. |
| Number fields and discriminants | Six standalone extraction candidates, including the bound $v_\ell(\lvert\operatorname{disc}K\rvert)\le [K:\mathbb Q](1+[K:\mathbb Q])$. |
| Prime-torsion descent | Arbitrary-prime point divisibility, common-root exclusion for division polynomials, torsion-valued cohomology, cocycle kernel fields and degree bounds, ramification control and finite-level torsion induction. |
| Unrestricted strong-BSD proof development | Latest source: `TB15_284Q4_fullBSD_Q.lean`, 2,372 lines. |

[December 12 research inventory](docs/strong-bsd-2026-12-12/README.md) · [Declaration and receipt ledger](docs/strong-bsd-2026-12-12/SESSION_INVENTORY.md) · [Archived December 11 tower](solve/strongbsd/TOWER.md)

The universal conjecture remains the active proof objective. The latest whole-proof source retains the uniform Sha exponent, local decomposition, rank equality and leading-coefficient obligations, along with the continuation dependency. The completed tower and independently useful descent developments retain their own theorem-level records.

## Research archive

The historical scan indexes **914 campaigns, 39,846 source files, 11,862 Lean files, 20,352 distinct source hashes and 2,562,787 declaration occurrences** across revisions. The later session inventory adds a separate research history of 6,829 archive entries and 738 byte-distinct Lean snapshots; overlap with the historical corpus has not been summed into a new unique-theorem total.

| Collection | Contents |
|---|---|
| [Historical research record](docs/HISTORICAL_README_2026-12-11.md) | Complete prior README, mathematical results, source fingerprints, boundaries and provenance. |
| [Stage 1 corpus index](stage1/2026-12-02/index/PASS1_SUMMARY.json) | Historical inventory and source-level indexing. |
| [Stage 2 research audits](stage2/2026-12-02) | Endpoint and release ledgers, exact Farey results, novelty review and audit scripts. |
| [Weak-BSD race](oracle/evidence/lts-arena-20261128/weakbsd/race) | Complete curve proofs and the modular/analytic development. |
| [Weak-BSD solve campaigns](oracle/evidence/lts-arena-20261128/weakbsd/solve) | Generalizations, certificates, isogeny classes, rank and whole-proof work. |
| [Universal weak BSD](solve/gapiso/whole) | Whole-proof generations and kernel logs. |
| [Positive-rank family campaign](oracle/evidence/bsd-positive-rank-20261130) | Family functional-equation work. |
| [Strong BSD](solve/strongbsd) | Frozen target, tower, dependencies, source history, receipts and reviews. |
| [December 12 inventory](docs/strong-bsd-2026-12-12/README.md) | Source/receipt manifest and the later descent work. |
| [Data manifest](DATA-MANIFEST.json) · [File manifest](FILES-MANIFEST.json) | Corpus provenance and fingerprints. |

## Replay

The historical build environment uses Lean 4.33.1 and FormalConjectures commit `9097e2f9`. The strong-BSD dependency pin and Stoll port are preserved in [deps](solve/strongbsd/deps).

The original runner scripts are [fire.sh](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/fire.sh) and [c41_build4.sh](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/c41_build4.sh). They expect the pinned historical workspace and compiled imports. The standalone strong tower can be checked from the corresponding FormalConjectures environment:

```sh
lake env lean solve/strongbsd/tower/Tower.lean
```

The defining receipt for a completed declaration is its transitive `#print axioms` output:

```text
[propext, Classical.choice, Quot.sound]
```

The repository preserves original compiler outputs, including experimental failures and open whole-proof attempts, so that each mathematical claim can be audited at its own declaration and revision. The [historical disclosure](DISCLOSURE-2026-12-02.md) and [novelty review](stage2/2026-12-02/NOVELTY_SEARCH.md) record the prior-art search and identified overlap.

---

**Jared Wilder** — research direction, orchestration, and the BSD proof estate; developed with Claude Code, GPT workspaces, Lean and Mathlib. Upstream mathematical and software contributions are identified in the [original research record](docs/HISTORICAL_README_2026-12-11.md) and [strong-BSD dependency documentation](solve/strongbsd/TOWER.md).
