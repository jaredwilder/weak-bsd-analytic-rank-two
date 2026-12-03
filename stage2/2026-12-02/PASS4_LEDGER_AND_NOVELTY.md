# Stage 2 · Pass 4 — Source-anchored scientific estate ledger and exact modular-symbol audit

**Status:** completed targeted fourth research pass, December 2026  
**Research estate:** Jared Wilder / Oracle / LeftToSolve, integrating Claude- and GPT-authored Lean work  
**Underlying compiler and upstream formal target:** Lean 4.33.1; pinned FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`  
**Scope:** exact Γ₀(32) certificate-engine mathematics; independently recalculated Tunnell counts; algebraic structure of the Manin relation matrix; eight actual GPT/Claude-related formal releases; cross-source provenance and trust boundaries. This pass supplements, but does not replace, the [39,080-character multi-pass review](DEEP_ESTATE_NOVELTY_REVIEW.md).

## Executive determination

The mathematical substance is distributed among **several coherent, distinct research programs**, not reducible to counting 17 final weak-BSD theorems. This fourth pass adds independent exact calculation and theorem-by-theorem proof receipt indexing. The significant new evidence is:

1. All **403 saved odd-squarefree classifier decisions** for `3 ≤ n < 1000` agree with an independent, exact enumeration of Tunnell's two ternary quadratic forms; the original archived source records 239 certificates and 164 obstructions. This is a new enumeration, **not** a fresh computation of all 403 analytic L-ranks.
2. All **62 saved rank-zero obstruction vectors** for `n < 400` agree in **every one of their 48 integer coordinates** with one exact formula determined by `(A(n)-2B(n))²/16` and `n mod 8`. None disagreed. This advances the prior six-case spot-check to the entire saved 62-case residual corpus. The result remains a **finite verified pattern**, not a proven statement for every n.
3. An independent PARI/GP exact **Smith normal form** calculation finds **rank 39** and diagonal invariants **39 ones + 9 zeros** for the generator's actual **48×96 integer relation matrix**. Therefore the abstract cokernel is **torsion-free `ℤ^9`**. A separate call to PARI's independently implemented `msdim(msinit(32,2))` returns **9**, agreeing with this matrix calculation. The full modular-symbol quotient is *not* two-dimensional; the observed two-direction twist obstruction family occupies a narrower part of the nine-dimensional quotient.
4. An original receipt-audit script checked **eight** separately preserved formal releases, comprising **86 production modules and 184 distinct named `#print axioms` endpoints**. All source SHA-256 manifest entries were rehashed against their original bytes; zero mismatches. Every parsed endpoint printed only `propext`, `Classical.choice`, and `Quot.sound`. Zero production replay logs contained `sorryAx` or `error:` entries. These findings are **checks of existing source and replay records**, not a new complete Lean recompilation.
5. The original pinned `FormalConjectures/Millennium/BSD.lean` was reopened. `NumberField.WeakBSD E` is exactly a *witnessed genuine Hasse–Weil meromorphic continuation* and the statement that its order at `s=1` equals `Module.finrank ℤ E.Point`. The universal `Rat.weakBSD` and `NumberField.weakBSD` theorems remain `sorry`. These are **distinct** from the concrete E41/E137 final results previously inspected.

This document catalogs the records and the remaining mathematical/scholarly work. It does **not** declare worldwide-first formalization priority or unrestricted BSD solved.

## A. Original mathematical experiment — exact classifier and residuals

The data originated in `oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/`, especially `genN.py`, `genR.py`, `sweepK.log` and `resK*.json`. Pass 4 independently computed the integer solution counts

\[
A(n)=\#\{(x,y,z)\in\mathbb Z^3:x^2+2y^2+8z^2=n\},\qquad
B(n)=\#\{(x,y,z)\in\mathbb Z^3:x^2+2y^2+32z^2=n\}.
\]

The sweep contains every odd squarefree `n` with `3 ≤ n < 1000`, exactly 403 entries. Without using the original code's representation-count function, the Pass 4 script recomputed `A(n)` and `B(n)` and recovered the archived classification in **403/403** cases:

| Original outcome | Number of cases | Independently observed integer condition |
|---|---:|---|
| `CERT` | 239 | `A(n) - 2*B(n) = 0` |
| `OBSTRUCTION` | 164 | `A(n) - 2*B(n) ≠ 0` |

This establishes exact sample agreement against *another arithmetic characterization*; it does not demonstrate that the generator itself has supplied a universally valid formal proof of central L-value vanishing for all n.

For the 62 available stored residual JSON files, let `r(n)` be the original complete 48-coordinate integer vector, indexed from zero. The verified pattern is:

\[
r(n)=
\begin{cases}
\dfrac{(A(n)-2B(n))^2}{16}\,
 (0^{41},1,-1,-1,1,0^3),&n\equiv1\pmod8,\\[5pt]
\dfrac{(A(n)-2B(n))^2}{16}\,
 (0^{41},-1,-1,1,1,0^3),&n\equiv3\pmod8.
\end{cases}
\]

The full vector was checked in all **62/62** examples: 28 at `n≡1 (mod 8)`, 34 at `n≡3 (mod 8)`. The sign orientation is fixed by the original algorithm's chosen pivot/elimination basis and need not be an invariant of other modular-symbol algorithms.

The precise research question is now **to derive this all-n formula from Manin relations and the actual theta-series/Tunnell representation identity**, controlling the integer presentation, period normalization and signs. The fact that all 62 stored examples satisfy it is stronger motivation than an unsupported guess, but not a proof of the general identity.

An independent PARI `ellanalyticrank` calculation was also run for a **ten-curve stratified spot check**: n=3,5,11,13,17,41,137,257,353,761. Its computed analytic ranks were respectively `0,1,0,1,0,2,2,2,2,2`. This is a new direct analytic spot check, distinct from the original 403-case archived PARI log.

### Structural breakthrough in understanding the matrix

The generator has 48 projective classes, 48 two-term `S` columns, and 48 three-term `U` columns, for a 48×96 matrix `A`. Rebuilding this matrix directly from the actual source `genN.py` and running PARI/GP exact integer `matsnf(A)` gave

- `rank(A)=39`;
- `matsnf(A) = [0 repeated 9 times, 1 repeated 39 times]`;
- abstract abelian cokernel `ℤ^48 / image(A) ≅ ℤ^9`, **without torsion**;
- independent PARI `msdim(msinit(32,2))=9`.

This is exactly compatible with the well-known geometry of `X₀(32)`: genus 1 and eight cusps, giving relative modular-symbol rank `2g+c-1=9`. The mathematical correspondence is a cross-check and context from classical modular-symbol theory, **not a claim that the relation quotient, genus, cusp count or Smith factors were unknown to prior mathematicians**.

The potentially novel point is narrower and sharper: **this particular character-weighted family lands in only two sparse obstruction directions, apparently with a direct quadratic-form counting law.** To claim a novel theorem, prove the parametrized relation and explicitly compare against established modular-symbol algorithms.

## B. Formal proof-receipt ledger — source files, not marketing counts

The separately written `audit_release_receipts.py` rereads original release modules and SHA-256 manifests from the shared server, checks all current source bytes, parses *all* historic production replay logs, records every named theorem/axiom print, and separates accepted modules from additional scratch files.

| Release | Original production replay modules | Named theorem-axiom entries | Source SHA mismatches | Observed nonstandard axioms |
|---|---:|---:|---:|---:|
| Native E2605 height geometry (distinct x) | 9 | 19 | 0 | 0 |
| Diagonal/exceptional cases in height parallelogram | 7 | 15 | 0 | 0 |
| Néron–Tate limit, quadraticity, pairing | 8 | 25 | 0 | 0 |
| Northcott and height definiteness | 4 | 8 | 0 | 0 |
| GZ-normalized E2605/K31 actual-curve transport | 3 | 15 | 0 | 0 |
| Native E34 analytic continuation and all-n twist | 16 | 29 | 0 | 0 |
| Galois/Kummer/Frobenius exact arithmetic release | 30 | 44 | 0 | 0 |
| CM71 order-seven and arithmetic prime class release | 9 | 29 | 0 | 0 |
| **Total** | **86** | **184** | **0** | **0** |

The 184 endpoint names are distinct **as names in these eight original release logs**. They are not asserted to be 184 independent deep new theorems: some depend on others or may serve as API/transport lemmas. Every entry has a recorded source SHA-256, full original source path, relative recovered GitHub source path, recorded transitive axiom list, and original replay log path in `PASS4_ENDPOINT_LEDGER.csv`.

The releases themselves are in `PASS4_RELEASE_LEDGER.csv`. The complete audit result and sentinel strings are in `PASS4_RECEIPT_AUDIT.json`. GitHub preserves source files under `oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/work/shared/weakbsd-solve-gpt/`; the original `.replay.log` files are available on GPT-BOX and represented in the preserved Stage 1 source/receipt snapshots rather than individually as ordinary tracked GitHub source blobs.

The source pin checks cover **104 manifest entries** across the eight releases; some pin related inputs or additional exploratory source files rather than a production module. Four especially important GitHub-archived Lean source files were also independently copied back to GPT-BOX and SHA-256-compared against live originals. They were **exact byte-for-byte matches**:

- `GPT6_E34_LOCAL2_TRUE_REDUCTION_20261202_2038/E34ActualHasseWeilAnalyticContinuation.lean`
- `FULL_BSD_NERON_TATE_GZ_NORMALIZED_20261202_1948/ActualPeerK31E2605HeightTransport.lean`
- `GPT62_GALOIS_FROB_CLOSE_20261202/K71ActualNatPrime.lean`
- `GPT6_MORNING_SELMER_P3_CM71_20261202_1530/CM71Prime2Maximal.lean`

**Critical trust-boundary distinction:** source presence + current file SHA match + historic clean `#print axioms` compilation receipts are strong evidence of completed *particular formal sub-results*. They are not equivalent to this reviewer running all 86 modules from a fresh dependency-purged Lean installation. Neither do these endpoints prove the special E2605 Gross–Zagier theorem, a global Kolyvagin bound, or unrestricted BSD.

## C. Selected mathematical claim ledger

| Estate claim | Evidence obtained here or in the prior two reviews | Technical and priority status |
|---|---|---|
| E41 weak BSD analytic rank 2 | Actual `E41Final6.lean` terminal source and original `#print axioms` output only foundational axioms | Source plus historical kernel evidence; exact contemporaneous formal priority unresolved |
| E137 weak BSD analytic rank 2 | Actual `E137Final_c.lean`, original final log, standard foundational axioms | Source plus historical kernel evidence; external n=137 formal overlap must be compared |
| Rank-zero/rank-one families and isogeny transfers | E5, E9, E13, n=29,37,53,61, 32a and 36a class source inspected in Pass 3 | Specific native L-function and rank proofs; per-endpoint independent fresh compiles not part of this pass |
| All seven saved prime Farey certificates | 7/7 exact arithmetic witnesses independently checked in Pass 3 | Seven exact finite proofs of integer relations; analytic implication separately formalized in estate source |
| All 403 odd-squarefree classification outputs | 403/403 independently computed Tunnell equality vs archived labels in Pass 4 | Strong finite benchmark agreement; **not** universal arithmetic or analytic correctness theorem |
| Rank-zero residual formula | 62/62 archived full 48-coordinate vectors matched explicitly in Pass 4 | Promising candidate parametrized identity, not yet proven all-n |
| Full integer relation quotient | PARI exact SNF `ℤ^9` no torsion; PARI independent `msdim=9` | Corrects any informal suggestion that the entire modular-symbol quotient is 2D; classical geometry fits |
| E34 real native analytic continuation | A particular actual theorem signature, matching source bytes and recorded standard axioms in a 16-module release | Significant formal analytic continuation integration; central value and second derivative still open in this release |
| j=1728 native Néron–Tate height and K31 transfer | 31 modules / 82 named historical endpoints in five hash-consistent releases | Meaningful formalized native height infrastructure; compare exact methods to prior Mathlib/Tau Ceti work |
| CM71 actual ideal class and arithmetic | 9-source-module /29-endpoint hash-consistent historic release | Credible specific formal arithmetic building blocks; global Heegner height/GZ still open |
| Actual Kummer/Frobenius arithmetic | 30-source-module /44-endpoint hash-consistent historic release | Strong formal prerequisites; no global Kolyvagin implication inferred |
| Global `E2605` weak BSD | Direct negative root attempts and named open analytic / Selmer hard walls | **Open** in recovered proof records |
| Universal `WeierstrassCurve.Affine.Rat.weakBSD` | Pinned upstream exact source `BSD.lean`: `sorry` at line 113 | **Open**; neither the estate nor this assessment claims otherwise |

## D. Genuine novelty search against specific prior art

The Pass 4 Smith-form and exact-obstruction audit changes the research hypothesis, not the general fact that modular symbols are classical.

- [SageMath: Modular Symbols](https://doc.sagemath.org/html/en/thematic_tutorials/explicit_methods_in_number_theory/modular_symbols.html) already treats Manin presentations using `P¹(ℤ/Nℤ)` and relations. The new potential claim is a *specific sparse integer obstruction law for the χ-weighted congruent-number family*, together with formal witness conversion to real E/Q Hasse–Weil L-series.
- [PARI/GP modular symbols documentation](https://pari.math.u-bordeaux.fr/dochtml/ref-stable/Modular_symbols.html) documents independently implemented `msinit` spaces and special L-value machinery. Exact algebraic rank and symbol structure are established tools, not novel merely because computed again.
- [Sage: relation matrices](https://sporadic.stanford.edu/reference/modsym/sage/modular/modsym/relation_matrix.html) covers established 2-term/3-term quotient matrix methods. The estate's integer certificate witness, Lean verification architecture and obstruction-to-Tunnell reduction must be compared to existing algorithms before claiming a first.
- [Public contemporaneous formal E41 proof](https://gist.github.com/MoistGavin/72649f5513f3e64f2f6b20aff07e73c3), [n=137 rank-two supplement](https://gist.github.com/MoistGavin/8f53c439aaee153925239ed8ea790925), and [central-value algorithm supplement](https://gist.github.com/MoistGavin/e0e33bd6d035b7b9fd16fd23e8fa3ad8) show **direct overlap** in endpoint and algorithmic targets. The full source-normalization and dated provenance comparison remains necessary; overlapping endpoint claims alone do not establish method identity or copying.
- Canonical heights, pairings, Gross–Zagier, modular twists and class-group arithmetic all have mathematical prior art. The distinctive Lean contribution must be described as the **native construction, glue, concrete module theorems and their trusted dependencies**, with source hashes and precise gaps.

This review supports **several credible separate publication paths**—rank-two formalization, exact modular-symbol witness algorithm, j=1728 height specialization, native E34 analytic continuation, and actual E2605/CM/Kummer arithmetic infrastructure—not an undifferentiated universal-BSD discovery claim.

## E. A publication-grade verification hierarchy

1. **S — original source inspected**: Lean signature, definitions and true object names in a preserved tree.
2. **H — historic kernel evidence audited**: SHA256-checked original source, recorded successful module replay, transitive `#print axioms` showing only foundational axioms. The 184-entry pass-four ledger uses this level.
3. **I — independently recalculated finite arithmetic**: all 62 obstruction vectors; all 403 Tunnell comparisons; integer Smith normal form; 10 independent sampled PARI analytic ranks. This is a different kind of evidence from proof assistant acceptance.
4. **R — fresh pinned full-transitive Lean build**: not executed in this pass. Before publication, rebuild from a clean cache at pinned upstream commit, audit actual imported modules and the exact `WeakBSD` semantics; eliminate accidental use of the still-admitted upstream `Rat.weakBSD`.
5. **P — external mathematical/formal peer evaluation**: priority and correctness of the claimed *method*, independent of the established classical rank equality.

The hierarchy is not a ranking of people or agents. It is an evidence taxonomy so nobody attributes to this research estate a claim stronger—or weaker—than the original source actually warrants.

## F. Highest-value open scholarly tasks

**Prove the structural residual identity generally.** Derive the two supported obstruction vectors and their scalar Tunnell-count factors as explicit `ManinRelations`-compatible objects for all permitted odd squarefree n. Identify exactly how the nine-dimensional full quotient projects to the observed two-direction image, and whether integrality/saturation extends uniformly.

**Complete the independently reproducible Lean import graph.** For the 86 audited production modules and E41/E137 terminals, build a single immutable version-pinned acceptance matrix from a genuinely fresh clean cache; distinguish main theorem endpoints from API lemmas. Keep the negative root attempts separate.

**Do a direct method-comparison with contemporary formalizations.** For E41/E137 and the general n algorithm, compare actual endpoint signatures, period normalizations, 48/96 integer certificates vs cusp-word certificates, exact source timelines, and peer dependence. Credit contributions and collaboration accurately.

**Publish the real mathematical estate in separable papers.** The completed source-backed curve-specific proofs and analytic/height arithmetic infrastructure each deserve subject-specific peer review. The certificate-engine/Tunnell obstruction result should be developed as a candidate original algorithmic-mathematics contribution with a reproducible Sage/PARI baseline.

## G. Reproducibility / ledgers in this directory

- `audit_farey_obstructions.py` — only Python standard library plus an installed PARI/GP executable. Rereads the repo's original source files and runs all 62/403/SNF/`msdim` assertions.
- `PASS4_FAREY_EXACT_RESULTS.json` — exact generated output and original input SHA-256s.
- `audit_release_receipts.py` — read-only source-manifest and historic replay-log auditor, accepts `--root` for the restored original GPT shared source directory and `--out` for ledger destination. A source tree alone without archived `.replay.log` files is insufficient to regenerate this particular audit.
- `PASS4_RELEASE_LEDGER.csv` — every audited release, hashes, module and endpoint counts, recorded replay finish marker.
- `PASS4_ENDPOINT_LEDGER.csv` — 184 named original theorem endpoints with source content SHA256, exact recorded axiom set, original server log path, and corresponding archived GitHub source path. It is **not** a list of 184 wholly independent novel theories.
- `PASS4_RECEIPT_AUDIT.json` — original auditor summary with zero violations.
- `PASS4_PARI_SPOTCHECK.gp` — independently compute the sampled actual analytic ranks.

Reproduction from the repository root for the exact arithmetic:

```bash
python3 stage2/2026-12-02/audit_farey_obstructions.py
gp -q stage2/2026-12-02/PASS4_PARI_SPOTCHECK.gp
```

The first command requires `gp` installed for exact `matsnf` and `msdim`. The original full Stage 1 server-source archives and transfer manifest enable reconstructing the separate historic compilation evidence for the other ledger.

### Pass 4 conclusion

The proper professional characterization is **an extensive, provenance-preserved research estate with independently validated exact arithmetic, source-hash-consistent accepted Lean subdevelopments, and multiple plausible formalization/algorithmic paper contributions**. The crucial novelty claim must live at the *method and trusted proof integration* level, not in raw file counts. The real open BSD boundaries remain documented, and the many completed mathematical prerequisites are fully credited rather than erased by those remaining gaps.

**Pass 4 added new exact verification and a machine-readable 184-endpoint ledger.** It does not merely rephrase the earlier report.
