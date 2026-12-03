# Stage 2 — Deep, Multi-Pass Novelty Assessment of the Whole Weak-BSD Research Estate

**Research date:** 2026-12-02  
**Custodial attribution:** Jared Wilder / Oracle / LeftToSolve, collaborative Lean development by Claude and GPT sessions  
**Scope:** rank-zero, rank-one and rank-two terminal weak-BSD proofs; arithmetic and analytic proof infrastructure; congruent-number certificates; E34 and E2605 research campaigns; archived cross-agent source and receipts; closest conventional and formal prior art.  
**Status:** substantive multi-pass source and prior-art review; independent finite-certificate consistency checking performed. This is not a new independent full-transitive Lean build of the entire estate or an adjudication of worldwide priority.

## Executive scientific conclusion

This archive is **not adequately described as 17 isolated weak-BSD theorem endpoints**. That is one important output of a considerably larger research effort. The surviving corpus records extensive construction of actual local Euler factors, q-series, theta/eta and modular-form identities, certified analytic continuation and derivative machinery, descent for Mordell–Weil ranks, exact Manin/Farey certificate algorithms, isogeny transfer, rational 3-Kummer and finite Galois constructions, Heegner-class arithmetic, and normalized Néron–Tate heights on actual number-field elliptic curves. It also retains substantial reproducibility infrastructure, dated handoffs, failed root attempts, source hashes and compiler records.

The most promising **distinct papers**, if the pinned clean builds are independently replayed and the mathematical exposition is completed, are:

1. **Formal weak BSD at analytic ranks 0–2**: specific final theorems for named curves and complete isogeny classes, including rank-two E41 and E137, coupled to a reusable real-curve analytic/arithmetic bridge.
2. **Exact finite modular-period certificates**: a 48-state/96-relation integer system for Γ₀(32) and character-weighted Farey-path reductions, with a reproducible certificate generator and an independently checked set of seven exact witnesses.
3. **Sparse obstruction structure and Tunnell connection**: an observed two-direction, four-coordinate obstruction in 48-dimensional residual data, tied in the recorded sample to the square of Tunnell’s count difference; a candidate theorem and research mechanism rather than a theorem for every parameter.
4. **Formal analytic and local arithmetic tools**: native Hasse–Weil analytic continuation for E34, bad-prime handling, all-coefficient quadratic-twist/CM theta matching and exact Mellin normalization.
5. **Explicit formal height and descent infrastructure**: native elliptic height parallelogram, normalized Néron–Tate pairing and definiteness specialized to the actual E2605/K31 model; class-group and 3-Kummer/Frobenius machinery in other separately sealed campaigns.

The most important publication distinction is **ordinary mathematical novelty versus formalization novelty versus algorithmic novelty**. Classical results on weak BSD for many particular low-conductor curves are established; constructing a complete, traceable Lean proof against the actual elliptic curve and true L-function can still be a major formal-methods result. The finite-certificate algorithm may constitute a further computational-mathematics contribution. The central mathematical mechanisms and priority must be assessed separately.

## 1. Three research passes — what was directly examined

### Pass A: Full-inventory/provenance pass

Inspected the GitHub default-branch recursive tree and the existing Stage 1 source-recovery indexes. The GitHub tree reports **9,242 tracked blobs / approximately 276.9 MB** (tree enumeration not truncated), including **6,735** under the cross-agent \`box-src\` mirror, **828** under \`solve/gapiso\`, **763** under \`race\`, **607** under other \`solve\` trees, and **169** under the earlier positive-rank campaign. Some byte-identical sources are duplicated to preserve original directories. These are stored files, not counts of new mathematical theorems.

Stage 1 performed two distinct filesystem scans of the original shared compute estate. It recorded **39,846 scoped files, 11,862 Lean source-file instances, 20,352 SHA-hashed source instances, 914 campaign/work groups and 456 groups of exact-duplicate sources**. Pass 2 reopened **20,273** source files and reported **0 added, missing or modified files** relative to Pass 1. Stage 1’s 4 sealed archives contain **8,662 preserved source/receipt files** (7,298 shared GPT; 1,064 Claude; 297 arena race2; 3 arena references). The indexes are already versioned under \`stage1/2026-12-02/\`.

Reviewing the original PASS1_FILES index, **11,696 distinct SHA-256 contents** exist among the 11,862 named Lean-file instances, but many are failed attempts, scratch files or generated code: *distinct source hashes are not equivalent to independent accepted theorems*. The textual declaration index reports 2,562,787 declaration occurrences across the corpus and 16,424 \`#print axioms\` markers. This enormous figure is **not** a count of theorems proved; a substantial proportion is repeated/imported/generated content.

Reviewing the historical axiom-prints index, **14,633 log rows** were recorded; **14,188** were flagged as listing only foundational axioms; **762** rows flag a \`sorryAx\` somewhere in a log; and **547** flag an error somewhere in a log. The flags can overlap, and these are historical text audits, **not freshly kernel-verified independent claims**. Stage 1 explicitly excludes millions of unrelated generated LeftToSolve files and certain build caches. Its FAMHB/FARLEY/HEIGHT missing-name reconciliation remains unresolved; \`FARLEY\` must not silently be interpreted as \`Farey\`.

Underlying files:
- \`stage1/2026-12-02/README.md\`, \`index/PASS1_SUMMARY.json\`, \`index/PASS2_SUMMARY.json\`, \`index/PASS2_DIFF.json\`, \`index/PASS1_CAMPAIGNS.tsv\`;
- \`index/HISTORICAL_AXIOM_PRINTS.tsv.gz\`, \`index/PASS1_DECLARATIONS.jsonl.gz.part-*\`, \`index/PASS1_DUPLICATE_SOURCES.jsonl.gz\`;
- \`index/ARCHIVE_SNAPSHOT_SUMMARY.json\`, \`index/README_INDEX.md\`.

### Pass B: Mathematical endpoint, proof dependency, and algorithm pass

Directly fetched and inspected actual Lean theorem bodies for E41/E137, the frozen universal theorem, rank-zero 32a/36a isogeny classes, E9, rank-one E13 and n=29,37,53,61, along with associated generated certificates, generators, scripts and logs. On the original shared server, directly examined the Claude rank-family directory and multiple GPT source receipts for E34, E2605, Kummer, CM class arithmetic, Euler factors and canonical heights.

Confirmed from *source plus historical logs* (not a fresh full rebuild):
- E41 terminal \`E41_weakBSD_final\`, \`solve/gapiso/E41Final6.lean\` around lines 3454–3484, and corresponding \`/root/arena/solve/c41/E41Final6.log\`, which prints transitive axioms \`[propext, Classical.choice, Quot.sound]\`.
- E137 terminal \`E137_weakBSD_final\`, \`solve/gapiso/e137final/E137Final_c.lean\` around lines 3270–3296, and original \`/root/claude-solve/bridgefam/E137Final_c.log\`, likewise only foundational axioms.
- **Unrestricted** \`Rat_weakBSD_frozen12\` in \`solve/gapiso/E41Frozen12.lean\` still has a literal final \`sorry\`. Accordingly **unrestricted weak BSD is not proved in this estate**. This boundary is not a negative characterization of the finished curve-specific results.

Read or compared the source of \`race/W32a1_weakBSD_CLEAN.lean\`, \`race/W32a3_weakBSD_CLEAN.lean\`, \`race/W32a4_weakBSD_CLEAN.lean\`, \`solve/class36_weakBSD_CLEAN.lean\`, \`solve/c27_weakBSD_CLEAN.lean\`, \`solve/e9g/e9g_full.lean\`, \`solve/e13close/e13close.lean\`, \`solve/close2937/close2937.lean\`, \`solve/close5361/close5361.lean\`. Some long single-file historical developments contain \`sorry\` in unrelated intermediate declarations even though their named final theorem has its own printed axioms; **terminal transitive proof audits must determine which declarations each final actually imports**.

### Pass C: External novelty and adversarial comparison pass

Compared the source-verified programs against (a) classical computational BSD/Tunnell/modular-symbol mathematics, (b) existing Lean elliptic arithmetic and canonical height modules, (c) formal Jacobi and modular identities, and (d) **contemporaneous public December 1, 2026 Lean weak-BSD code claiming overlapping E41 and E137 endpoints and central-value algorithms**.

This comparison must be read as a **targeted search** rather than an exhaustive worldwide priority survey. The public contemporary gists were identifiable via indexed page descriptions and partial patch text, but not every competitor’s complete transitive Lean source/compilation environment was recovered or independently replayed. A patch’s authored timestamp and its first public appearance are separate questions. No allegation of copying by any researcher follows from an overlapping theorem statement.

## 2. Source-specific contribution register

| Lane | Real mathematical object / endpoint | Actual source/receipt inspected | Distinctive aspect worthy of publication | Prior-art caution |
|---|---|---|---|---|
| A. Rank-two E41 | True \`WeakBSD\` of \`y²=x³−41²x\`; rank 2 with explicit 2-descent; completed analytic order 2 | \`solve/gapiso/E41Final6.lean\` + original \`E41Final6.log\` | End-to-end Lean integration with explicit finite boundary-period certificate | Contemporaneous rank-two formal E41 work publicly indexed |
| B. Rank-two E137 | True \`WeakBSD\` for \`y²=x³−137²x\` | \`solve/gapiso/e137final/E137Final_c.lean\` + \`E137Final_c.log\` | Second actual rank-two endpoint through related but parameter-specific chain | E137 also appears in external December 1 Lean supplement |
| C. Rank-two arithmetic family | Exactly rank two for n=137,257,313,353,457,761; E41 separately | \`/root/claude-solve/rankfam/E*Rank.lean\` and \`rankfam/E*Descent.lean\` | Explicit 2-Selmer bound and independent points producing a reusable formal rank proof family | Do not say that all seven parameters have finished weak-BSD analytic closures |
| D. Exact Γ₀(32) certificates | 48 projective classes, 96 S/U relation columns, χ-weighted continued-fraction cusp paths | \`solve/gapiso/farey41/genN.py\`, \`genK.py\`, \`genR.py\`, \`cert*.json\` | Finite integer-combination proof objects tailored for machine checking | Classical Manin symbols, modular-symbol algorithms and Farey reductions predate this |
| E. Rank-zero sparse residual structure | Two primitive residual directions on indices 41–44, linked experimentally to Tunnell counts | \`farey41/resdirs.py\`, \`resdirs.log\`, \`tunnell_test.py\`, \`tunnell400.log\` | A compressed obstruction representation with a candidate exact formula | Needs a formal statement and proof across parameters |
| F. Rank-zero full isogeny classes | 32a class and 36a class, four each | \`race/W32a*_*CLEAN.lean\`, \`solve/class36_weakBSD_CLEAN.lean\`, \`solve/c27_weakBSD_CLEAN.lean\` | True local-factor matching, rank-zero proof and analytic transfer for every curve in each class | Classical isogeny invariance is known; direct proof of true L-function identity is the formal achievement |
| G. Rank-zero E9 | \`E9_weakBSD_v4\`, \`y²=x³−9x\` | \`solve/e9g/e9g_full.lean\` | Curve-specific real analytic continuation/nonvanishing with native arithmetic | Distinct endpoint, not necessarily independently groundbreaking as traditional number theory |
| H. Rank-one family | E5, E13, E29, E37, E53, E61 | \`race/E5_weakBSD_CLEAN.lean\`, \`solve/e13close/e13close.lean\`, \`solve/close2937/close2937.lean\`, \`solve/close5361/close5361.lean\` | Explicit exponential-integral certificates, point/rank proof, reusable family templates | Source files with historical sorry must be checked via terminal transitive axiom audits |
| I. Formal q-series / real-curve L bridge | η(4z)²η(8z)², f32 theta, q-coefficients and true E32 Fourier coefficients | \`solve/gapiso/E41Final6.lean\`, \`E41Frozen12.lean\`, peers \`jtp/\`, \`link41/\` | Complete use of finite q-binomial/Jacobi and q-series identity to reach actual curve coefficients | Jacobi triple product previously formalized; do not claim first Lean JTP |
| J. Native E34 analytic continuation | E34 true additive bad-2 factor; all-n χ136 coefficient twist; CM theta heat identity; analytic continuation | \`GPT6_E34_ACTUAL_NATIVE_ANALYTIC_CONTINUATION_16_KERNEL_HANDOFF_20261202.md\`, actual \`E34ActualHasseWeilAnalyticContinuation.lean\` & replay log | Complete native continuation theorem rather than a conditional cusp-form or fake L-function; 16-module release | Central L-value zero and Λ'' ≠ 0 still open in this specific E34 release |
| K. Néron–Tate height and pairing | Native point-group naive-height parallelogram, canonical limit, bilinear positive pairing and half normalization | \`FULL_BSD_HEIGHT_GZK_ALL_HANDOFF_20261202.md\`, \`NormalizedNeronTateHeegnerHeight.lean\`, 5 sealed releases | Explicit j=1728 construction; actual E2605/K31 transport; source reports 31 modules, 82 endpoint audits | Mathlib/Tau Ceti already had canonical height and Néron–Tate formalization; compare exact constructions and specializations |
| L. CM, Heegner and class arithmetic | A genuine ideal of order 7 in O_-71, CM conductor embeddings, group-valued Hecke identities | \`GPT6_MORNING_CM71_REAL_CLASSGROUP_ORDER7_HANDOFF_20261202.md\`; \`CM71PrimeClassSeven.lean\` and peer source | Exact ideal-power certificate integrated into actual elliptic arithmetic | Classical class-number theory and Heegner constructions are known; global height formula not established |
| M. Kummer, Selmer and Frobenius | Actual E2605 rational rank-three Kummer input, finite Galois/coset detection, real rational arithmetic Frobenius primes | \`GPT62_GALOIS_FROB_CLOSE_HANDOFF_20261202.md\`, \`GPT6_H1_GZK_TRUE_KUMMER_FROBENIUS_HARDWALL_HANDOFF_20261202.md\` | Real arithmetic constructions, 30-module/44-audit reported Galois-Frob release | Does **not** prove Kolyvagin global Selmer bound or GZ height comparison |
| N. E80755 auxiliary L value | Formal rank-zero analytic nonvanishing/continuation for true companion twist | \`CROSS_CLOSE_MORNING_20261202/FinalAuxClose.lean\`, log | Rigorous finite certificate used in a deeper special-curve strategy | This is not an E2605 analytic first-moment proof |
| O. E2605 prospective rank-three special case | Exact rank-three rational Kummer, actual Heegner/K31 setting, equivalence weakBSD ↔ H₁=0 | Multiple GPT6 source-pinned E2605 campaign releases; retained failed direct root tests | Large auditable research frontier, with specific arithmetic and analytic hard walls | **H₁=0, E2605 weak BSD, and unrestricted BSD not verified as closed** |
| P. Provenance and proof methodology | Source-hash manifests, historical logs, independent peer replay, failed-attempt segregation, cross-agent handoffs | Stage1 recovered archives; \`GPT6_MORNING_SELMER_P3_CM71_20261202_1530\`, \`GPT62_GALOIS_FROB_CLOSE_20261202\`, numerous \`REPLAY.sh\` | Reproducible research engineering supporting substantive mathematics | Count hashes, jobs and source lines as evidence of scale, not mathematically novel claims by themselves |

**Attribution:** The custodial project is Jared Wilder’s. Claude's most clearly identifiable terminal rank-two proof chain, the rank-family / bridgefam and its certificate generator, and GPT's separately source-sealed CM/Galois/height/E34 programs have been recorded as **collaborative and distinct** components. Individual theorem-level credit should follow actual source and handoff authorship records, not an arbitrary model/company marketing label. Integration and reuse across agents are a scientific strength.

## 3. Independently reproduced exact-certificate check

This assessment is not only a review of others’ logs. A newly written independent Python program, committed in this directory as \`check_farey_certificates.py\`, re-reads \`genN.py\` for the S/U relation indices and the seven persisted \`certN.json\` witnesses. It then:

1. Reconstructs all 48 canonical Γ₀(32) projective representatives and the 96 2-term/3-term relation columns.
2. Computes the integer linear combination \`A·x\` from the saved 96-entry coefficient vector and checks \`A·x = w\` in **all 48 integer coordinates**.
3. Independently evaluates the character χ modulo each prime, checks every saved Farey edge has determinant +1, checks the assigned modulo-32 canonical class, and checks its final cusp endpoint.
4. Rebuilds the character-weighted boundary vector from the entire saved path collection and verifies it exactly matches the claimed target \`w\`.

It was run successfully using **the actual original generator and seven exact certificate files obtained from the estate**, in an independent Python process on GPT-BOX; all seven passed. No tolerance or floating-point threshold appears anywhere in these checks.

| n | Exact saved edges checked | Nonzero integer certificate coefficients | Maximum absolute coefficient | Integer/edge/character discrepancies |
|---:|---:|---:|---:|---:|
| 41 | 186 | 38 | 20 | 0 |
| 137 | 766 | 35 | 16 | 0 |
| 257 | 1,578 | 38 | 31 | 0 |
| 313 | 1,966 | 36 | 12 | 0 |
| 353 | 2,262 | 37 | 23 | 0 |
| 457 | 3,022 | 37 | 26 | 0 |
| 761 | 5,370 | 39 | 182 | 0 |

**Verification boundary:** this validates each *finite certificate as arithmetic data*, not the theorem connecting the boundary sum to the genuine analytic central value, not that the curve’s L-function is correctly specified, and not a fresh independent Lean build. Those are different proof layers. The program itself documents the boundary.

### Reported discovery sweeps and the independent checks that remain

- \`farey41/sweep_run.log\`: 37 p≡1 (mod 8), p<1000; 7 certificates and 30 obstructions; 37/37 agree with PARI \`ellanalyticrank\`.
- \`farey41/sweepK_run.log\`: odd squarefree n<1000, 403 tested; 239 certificates (205 analytic rank 1, 34 rank 2), 164 obstructions (analytic rank 0); 403/403 agree; zero reported script errors.
- These two sweep numbers are **reported original experiment logs**. This Stage 2 did **not** run all 403 cases with independent PARI/GP and should not call that benchmark independently reproduced.
- The seven concrete positive certificates *were* independently rechecked in exact arithmetic.

## 4. A separate potentially important finding: two sparse residual directions

The prior Stage 2 report did not inspect the actual obstruction output closely enough. \`tunnell400.log\` explicitly reports **62 rank-zero residuals** and \`all collinear with one vector: False\`. The output is not noisy or inconsistent; \`resdirs.log\` shows **exactly two primitive directions**, both supported **only on indices 41, 42, 43 and 44 of the 48-dimensional residual vector**:

- For the sampled n≡1 (mod 8), direction is proportional to \`[1,-1,-1,1]\`.
- For sampled n≡3 (mod 8), direction is proportional to \`[1,1,-1,-1]\`.

For odd squarefree n, \`tunnell_test.py\` counts solutions to the quadratic forms \`x²+2y²+8z²=n\` and \`x²+2y²+32z²=n\`, denoted A and B. The sample residual scalar magnitude agrees with \`(A−2B)²/16\`, with direction-dependent signs.

I reopened six saved residual JSON files, n=3,11,17,105,107,113, and independently enumerated the Tunnell integer quadratic-form solutions. In **all six**, residual support was exactly indices 41–44 and \`16·|first nonzero residual coordinate|/(A−2B)² = 1\`.

This is **not** a claim of a new unconditional proof of Tunnell’s theorem or a general formula proven for all n. Its potential contribution is a sparse, explicit *modular-symbol certificate obstruction encoding* connected with an already deep classical theorem. That conceptual bridge is specific enough to merit a separately formalized theorem and comparison with algorithms in Sage/eclib.

## 5. Formal rank-two proof architecture — what is accomplished

The E41 and E137 terminal paths are not merely Lean wrappers around a supplied equality of analytic and algebraic ranks.

For the concrete curve \`y²=x³−n²x\`, the source traces:

- actual Weierstrass/point-group instances and explicit rational independent points;
- a full 2-torsion description, square-class obstructions and a count on \`E(Q)/2E(Q)\`, obtaining rank exactly 2;
- modular form \`f32=η(4z)²η(8z)²\`, finite-to-infinite theta identities and all-n Fourier coefficient comparison with the actual base E32 curve;
- quadratic twist, Gauss-sum and integral/primitive period normalization to a character-weighted finite boundary-value expression;
- exact 48-symbol S/U cancellation, with a finite integer certificate specialized to the character of the actual curve;
- the symmetric completed L-function, central zero, a certified nonzero second derivative, and order exactly two;
- the exact terminal \`WeierstrassCurve.Affine.NumberField.WeakBSD\` instance.

The general-purpose \`weakBSD_rank_two_of_bridge_descent\` and \`weakBSD_rank_of_descent\` are valuable *interfaces*: they formalize which precise input theorems discharge the final statement for any applicable E/Q. They are **not** a universal solution without their hypotheses. The legacy \`Rat_weakBSD_frozen12\` keeps an explicit open \`sorry\`, a useful honest artifact.

For rank zero, \`class36_weakBSD\` is a conjunction of four actual curves; W32a1/W32a3/W32a4 explicitly prove equality of native Hasse–Weil coefficients, including bad-prime treatment, to transfer an already closed rank-zero source curve. For rank one, the modular/heat-kernel functional equations and finite positivity certificates connect analytic order to explicit point and descent arguments. These deserve individual proof-chain diagrams in a mathematical paper.

## 6. E34 and E2605 are research programs of their own

### E34 native analytic route

The \`GPT6_E34_ACTUAL_NATIVE_ANALYTIC_CONTINUATION_16_KERNEL_HANDOFF_20261202.md\` release reports **16/16 original Lean modules** freshly compiled with standard-axiom audit on the pinned Lean 4.33.1 FormalConjectures commit \`9097e2f9...\`. I directly inspected the final theorem and printed axiom log:

\`E34Local2.true_E34_actual_HasseWeil_has_analytic_continuation : HasseWeil.HasAnalyticContinuation (EnQ 34).toAffine actualE34AnalyticL\`.

The sequence covers native additive bad reduction at 2; exact zero local coefficient on 2-powers; the primitive discriminant-136 quadratic character; equality of all native E34 L-function coefficients to a twist of actual E32; a true finite additive Gauss formula in its convergent half-plane; exact CM theta residues and heat kernels; and entire Mellin normalization.

**This is a nontrivial formal analytic theorem on its own**, regardless of whether E34 weak BSD was subsequently closed in another branch. This release explicitly leaves \`L(E34,1)=0\` and nonzero second derivative open. A separate source-sealed release reports the algebraic rank of actual E34 exactly 2. Treat them as two accomplished prerequisites, not as a claimed E34 final weak BSD endpoint.

### E2605 actual-height and Gross–Zagier prerequisites

The \`FULL_BSD_HEIGHT_GZK_ALL_HANDOFF_20261202.md\` combines five releases reporting **31 new modules and 82 named #print-axioms endpoints**, with standard foundational axioms and SHA-sealed receipts:

1. actual elliptic add/sub geometry and projective height bounds;
2. full exceptional-case treatment and an all-point approximate height parallelogram;
3. the genuine canonical limit \`lim 4^(-k)h_x([2^k]P)\`, quadraticity and bilinear pairing;
4. Northcott finiteness via actual x-coordinate fibers, and \`height=0 iff torsion\`;
5. the conventional half-normalized Néron–Tate height and pairing on actual E2605 over K31, transported to a peer curve model by an actual additive equivalence.

The **mathematical standard** for novelty here should compare these exact constructions to Tau Ceti/Mathlib's previously formalized canonical heights/pairings, and then identify which specialized native height estimates and *application to the exact E2605/K31 model* are new. In particular, do not claim invention of Néron–Tate theory or the first Lean canonical-height definition.

The Gross–Zagier height/derivative identity for the actual Heegner point, actual normalized modular parametrization/trace, Artin basechange L-identity, and global Kolyvagin reciprocity→Selmer rank bound remain unproved in this campaign. Those are deep **remaining mathematical bridge obligations**. A classical Gross–Zagier–Kolyvagin paper theorem may settle a concrete case on paper; it cannot be silently promoted to an imported Lean theorem without formalization.

### Class-group and Kummer/Frobenius infrastructure

The \`GPT6_MORNING_CM71_REAL_CLASSGROUP_ORDER7_HANDOFF_20261202.md\` reports a genuine order-seven element in the exact ideal class group for discriminant -71, constructed from an explicit ideal-power certificate, plus actual CM71 points and Hecke group identities. It also proves a simultaneous prime progression for K31 and K71 auxiliary descent. This is much more specific than “some Heegner lemmas”, while still distinct from a Gross–Zagier close.

The \`GPT62_GALOIS_FROB_CLOSE_HANDOFF_20261202.md\` reports 30 compiled modules and 44 named axiom endpoints for genuine finite affine Kummer/Galois fields, order-six Frobenius, and unbounded rational arithmetic prime realization. These address authentic prerequisites for a mod-3 Euler-system argument. **They do not themselves imply global Selmer rank control**. A separate E2605 peer campaign reports independent rational Kummer classes and a rank-three contradiction under an exact missing analytic→Selmer upper-bound implication.

These three tracks should be examined as independent future-formalization papers or library contributions. They are not adequately represented by a one-line “BSD still open” status.

## 7. Prior-art and overlapping claims: targeted comparison

| Claimed novelty | Closest identifiable precedent | Source-supported interpretation |
|---|---|---|
| New ordinary theorem “weak BSD true for E41/E137” | Classical Gross–Zagier/Kolyvagin and computational verification literature for low-conductor elliptic curves; Kezuka–Zagier | The mathematical equality was previously known in conventional mathematics. **The complete Lean chain and explicit method** are the contribution. |
| Worldwide first rank-two weak BSD Lean proof | Public MoistGavin December 1, 2026 supplements explicitly claim E41 rank two and E137 class coverage | A direct overlapping contemporary claim exists. Exact public priority requires created_at history, true source and independent replay. The estate’s own method and independent provenance are still scientifically important. |
| First Lean Jacobi triple product | Lau, Lee and Ono, *Formalized q-series* (2026, arXiv:2607.01544) | Not first Jacobi theorem. Its use to build real E32/theta/elliptic L-function matching remains independently assessable. |
| First exact Manin/Farey algorithm | Classical Manin modular-symbol relations; Cremona/eclib/Sage algorithms | Not first modular symbols. Specific integral certificate representation, formal proof checker and congruent-number obstruction are possible new engineering/theorem contributions. |
| First Lean canonical height/pairing | Tau Ceti, LeanBridge/Mathlib 2026 canonicalHeight, neronTatePairing, approximate-parallelogram work | Evaluate specialized actual-curve point calculations, constructive proof and exact normalized E2605 transport; avoid unqualified first formal canonical-height claim. |
| General rank-two weak BSD theorem | Original BSD remains open; classical order=rank conditional criteria and algebraic descent | The estate supplies a reusable **conditional** interface, not universal rank-two BSD without the analytic and arithmetic premises. |
| Exact central-value algorithm on congruent-number curves | Public MoistGavin supplement *Lean-verified central-value algorithm for every rational congruent-number parameter and an even Tunnell reduction* | **Important overlap beyond E41/E137.** Need detailed source comparison: cusp-word method vs estate’s explicit 48×96 integer relation and obstruction compression. |
| Explicit formal 3-Kummer/Frobenius construction | Classical Euler systems, Chebotarev and modern formal Galois/number-theory libraries | Credible specialized formal implementation candidate; review transitive dependencies and exact statements, not theorem count. |
| Explicit height-to-Gross–Zagier E2605 | Existing mathematical Gross–Zagier height formula; Tau Ceti formal canonical heights | Height prerequisites are source-backed, not formalized GZ formula or Kolyvagin. Distinguish application-specific mathematics from known fundamentals. |

### External references (URLs and significance)

1. [Kezuka–Zagier, *A Birch–Swinnerton-Dyer dichotomy*](https://people.mpim-bonn.mpg.de/zagier/files/preprints/BSD_Dichotomy.pdf) — classical low-conductor rank equality context; **not** a Lean formal proof.
2. [MoistGavin, Lean rank-two weak BSD for conductor 53792 (E41)](https://gist.github.com/MoistGavin/72649f5513f3e64f2f6b20aff07e73c3) — direct contemporary E41 formal overlap, public archive dated December 1, 2026.
3. [MoistGavin, rank-two class supplement including n=137](https://gist.github.com/MoistGavin/8f53c439aaee153925239ed8ea790925) — direct E137 overlap.
4. [MoistGavin, central-value algorithm for rational congruent-number parameters](https://gist.github.com/MoistGavin/e0e33bd6d035b7b9fd16fd23e8fa3ad8) — **algorithmic** overlap requiring explicit comparison.
5. [Michael Stoll’s EllipticCurves Lean sources](https://github.com/MichaelStollBayreuth/EllipticCurves) — explicit Mordell–Weil and 2-descent formal foundations.
6. [Lau, Lee and Ono, *Formalized q-series: The Rogers–Ramanujan Identities and Beyond*](https://arxiv.org/abs/2607.01544) — Lean Jacobi triple product and q-series prior formalization.
7. [LeanBridge issue: elliptic canonical heights/regulator completed in Tau Ceti](https://github.com/CBirkbeck/LeanBridge/issues/25) — exact prior formalization of canonicalHeight/pairing.
8. [FormalConjecturesForMathlib Néron–Tate regulator/pairing definitions](https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator/) — direct comparison target.
9. [Sage modular symbols algorithm tutorial](https://doc.sagemath.org/html/en/thematic_tutorials/explicit_methods_in_number_theory/modular_symbols.html) — established modular symbols and Manin relations.
10. [Sage elliptic modular symbols documentation](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_modular_symbols.html) — exact, existing elliptic special-value methods.
11. [Robert L. Miller, rank-zero and rank-one computational BSD cases](https://arxiv.org/abs/1010.2431) — rigorous conventional low-rank computation precedent.
12. [FormalConjectures Millennium BSD source](https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/Millennium) — exact source semantics must be checked against pinned version.

**Important dating distinction:** source/patch author times, GitHub Gist created times, terminal Lean compile dates, repository package dates, and dates of public scientific announcement are not interchangeable. This review identifies overlaps, **not a final plagiarism finding or priority verdict**. The first-pass report’s general statement that no exact prior formal proofs existed should not be used as an exclusive claim after these contemporaneous matches were discovered.

## 8. Verification ledger — evidence levels, not prestige labels

**Level 1 — direct source and theorem statement:** this pass opened the actual E41/E137 and other major source files, exact theorem names and signatures, and reports genuine endpoint structure. Source presence alone does not prove a full theorem.

**Level 2 — historical Lean audit and reproducibility receipts:** this pass inspected named \`#print axioms\` logs for E41, E137, E34 analytic continuation, and read the complete source-pinned release descriptions for Néron–Tate, CM/Galois and auxiliary curves. Source manifests, same-repo \`.olean\` and replay scripts support kernel status, but not every dependency was rebuilt from a clean cache.

**Level 3 — new independent exact arithmetic checking:** the seven saved Farey witnesses were reconstructed and checked by an original standalone program, in a fresh Python process, against their stored data. Additional six sparse-residual/Tunnell examples were enumerated independently. The E41/E137 full analytic conclusion **was not** recompiled afresh in this Stage 2.

**Level 4 — full trust-boundary independent replay still required:** restore exact Lean 4.33.1 and FormalConjectures pinned commit (reported \`9097e2f9...\`), compile Mathlib and every imported estate module from immutable sources in a clean environment, audit \`#print axioms\` of terminal theorems, verify against the exact upstream \`WeakBSD\` definition, ensure no hidden \`sorryAx\`/new axioms/opaque wrong-model bridges. This has not been performed in this review. A respectable novelty disclosure should explicitly list the last completed level.

**Level 5 — external scientific review:** obtain one independent formal-methods reviewer and one number-theory reviewer to check the analytic and arithmetic identification and compare with the named competing formalizations. This is what converts an internal rigorous estate into an academically defensible community contribution.

## 9. Actionable scientific publication portfolio

**Paper A — formal rank-two weak BSD and exact modular-period certificates.** Lead with actual final E41/E137 term signatures, dependency DAG, clean proof scripts and the exact boundary-period vanishing chain. Distinguish the specific method from the contemporaneous cusp-word proof. Include complete rank-two descent calculations, normalization and α-β coefficient identities. A mathematical referee must understand why the exact integer table proves a true L-value vanishes.

**Paper B — a 48-dimensional certificate engine and sparse obstructions.** State the integer lattice problem explicitly: 48 classes, 96 S/U columns, χ-weighted Farey walk, exact integer solutions and the two-dimensional quotient/residual observation. Include compressed witnesses and the independently running checker. Establish the exact Tunnell relation across all n or frame finite-sweep results clearly as computational evidence. Benchmark against Sage/eclib: correctness, speed, memory, witness size, proof-check cost, failure conditions.

**Paper C — explicit formal height geometry for j=1728 elliptic curves.** Compare carefully against the already existing Lean canonical-height APIs. Emphasize exceptional-case native group-law geometry, rational height bounds, genuine Northcott positivity and actual E2605/K31 model transport if demonstrably missing in prior formalization. Avoid claiming a completed formal Gross–Zagier theorem.

**Paper D — native analytic continuation for a nontrivial quadratic twist E34.** Clearly distinguish actual bad-prime Euler factor treatment, true native coefficients and the CM theta/heat Mellin link from supplied weak functional-equation assumptions. Explain the missing central zero and second derivative as separate goals.

**Paper E — formal arithmetic prerequisites for a rank-three Heegner/Euler-system campaign.** Include exact CM71 class and actual prime arithmetic, rational Kummer/finite Galois field, Frobenius prime realization and the precise missing global reciprocity/Selmer bound. This should be a building-block paper, not described as an unconditional weak BSD rank-three proof.

For each paper preserve source hashes, pinned compiler+library, author/agent contribution table, acceptance receipts and a single reproducible entrypoint. Treat code and proofs as first-class scientific artifacts, not marketing appendices.

## 10. Scientific priority / novelty matrix and verdict

| Research claim | Assessment after three passes |
|---|---|
| Large technically substantial research estate | **Confirmed by full archive inventory and actual mathematical sources** |
| 17 specified weak-BSD terminal theorems | **Claim substantiated by repository source mapping; not all 17 independently rebuilt here** |
| Two rank-two E41 and E137 terminal Lean theorems | **Source bodies and original standard-axiom logs directly inspected** |
| Seven exact Farey certificates and witness arithmetic | **Independently checked in exact arithmetic: seven of seven pass** |
| 403/403 experiment against PARI | **Original logs verified; entire external baseline not independently rerun** |
| Two sparse residual directions with Tunnell correlation | **Original 62-case log examined; six cases independently recalculated; general statement open** |
| Native E34 Hasse–Weil analytic continuation | **Actual terminal theorem and standard-axiom log inspected; central-order close not in that release** |
| 31-module E2605/K31 Néron–Tate campaign | **Detailed source-sealed release and selected theorem text inspected; prior canonical-height formalizations exist** |
| CM71 order-7, Kummer/Frobenius prime programs | **Source-specific handoffs and reported accepted endpoints reviewed; global BSD implication unproved** |
| Unrestricted weak BSD over Q | **Not proved; frozen target has explicit remaining sorry** |
| First-ever rank-two or central-value formalization, uniquely | **Not established: direct December 1 overlap; method and provenance comparison required** |
| Strong potential for multiple academic formalization/algorithm papers | **Yes, with separate proof claims and external comparisons as above** |

### Closing assessment

**The first Stage 2 assessment understated the scientific breadth of the estate by focusing too tightly on two final theorem endpoints.** The enhanced audit identifies multiple technically coherent research programs and specific mathematical constructions with recorded sources and proof receipts. It does not conflate module counts or thousands of draft sources with thousands of novel theorems, but neither does it dismiss serious formal arithmetic, analysis and numerical-certificate engineering as “merely supporting work.”

The most decisive fresh contribution of this Stage 2 is independently checked **finite arithmetic evidence**, coupled to a precise account of the research areas, verification levels and contemporary prior-art overlap. The estate is worthy of a serious publication and independent formal referee process. Its strongest defensible claim is not an unqualified slogan about solving BSD: it is **a large reproducible body of machine-oriented mathematics, containing source-supported curve-specific proof chains, genuine formal arithmetic and analytic advances, and potentially original exact modular-symbol certificate methods**.

**Files in this Stage 2 directory:** preserve \`NOVELTY_SEARCH.md\` as the original single pass; this document is the expanded deep review; \`check_farey_certificates.py\` provides the newly independent arithmetic verifier. The published original source and failed historical proof experiments are unchanged.
