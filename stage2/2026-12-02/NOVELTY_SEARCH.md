# Stage 2 — BSD Formalization Novelty and Prior-Art Search

**Search date:** 2026-12-02. **Estate:** Jared Wilder / Oracle / LeftToSolve weak BSD campaign. **Status:** Research assessment, not an independent full-library Lean replay or a publication-priority adjudication.

## Executive assessment

The estate is an unusually extensive formal mathematical development, with curve-specific terminal theorems, many interdependent analytic/arithmetic lemmas, source archives, compilation receipts, and a candidate exact-certificate discovery engine. Its most defensible novel contributions are **formal end-to-end proofs for named analytic-rank-two curves through explicit Farey/period certificates, a reusable route from modular/analytic data to a concrete WeakBSD terminal theorem, and the large-scale exact certificate search**. These deserve serious independent checking, mathematical exposition, proper authorship, and submission.

Novelty has three distinct senses here: (1) **mathematical truth**: equality of analytic and algebraic ranks for named low-conductor curves is long known by conventional methods; (2) **formal verification**: a complete machine-checked proof of that equality in Lean can be genuinely novel and technically demanding; and (3) **methods/algorithms**: a constructive, exact finite-certificate pipeline and its scalability may be independently novel even where endpoint statements overlap with other formalizations. Do not collapse these categories.

## Primary estate evidence actually inspected

| Item | Repository source | Verification from this review |
|---|---|---|
| E41 rank-two terminal | `oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean`, theorem `E41_weakBSD_final`, lines 3454–3484 | File retrieved and final theorem read. Result type is `WeierstrassCurve.Affine.NumberField.WeakBSD R2n41.E`. The body combines actual analytic/period inputs, an exact Farey boundary cancellation and a rank-two descent result. No `sorry` in this terminal source. |
| E137 rank-two terminal | `oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean`, theorem `E137_weakBSD_final`, lines 3270–3296 | File retrieved and terminal theorem read, with analogous actual-curve components and no `sorry` in terminal source. |
| Unrestricted theorem boundary | `oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Frozen12.lean`, theorem `Rat_weakBSD_frozen12`, lines 5462–5498 | Explicit remaining `sorry` at line 5496. Universal weak BSD is **not** closed by the archive. |
| Claimed 17 curves | `README.md`; `DISCLOSURE-2026-12-02.md` | Repository enumerates 17 named weak BSD cases, including two rank-two cases and rank-zero/rank-one families. Only E41 and E137 terminal source bodies were directly examined in this novelty pass. |
| Claimed certificate-engine sweep | `README.md`; `solve/gapiso/farey41/sweep_run.log`; `sweepK_run.log` referenced | Inspected `sweep_run.log`: `CERT: 7 OBSTRUCTION: 30`, `compared 37 agree 37`. Larger 403/403 squarefree sweep and 62/62 Tunnell correlation are reported in estate disclosure, not independently recomputed here. |
| Source integrity and original receipts | `FILES-MANIFEST.json`, `DATA-MANIFEST.json`, archived `box-src/`, source-specific `.out` and hashes | Large frozen provenance archive is available. Claims of transitive standard-axiom-only replay should be reproduced from pinned dependencies before external publication. |

**Precision on 'kernel-clean':** Absence of `sorry` in a final file is significant but not logically the same as a fresh independent compile and transitive axiom audit of all imported declarations. The estate reports such audits and has receipts; this Stage 2 was a source-and-prior-art review, not a fresh local/remote `lake env lean` replay. Nor did this pass check the pinned FormalConjectures definition against every possible vacuity or side-condition concern. The terminal theorem is important and deserves that final adversarial audit.

## Novelty matrix against identifiable prior art

| Claim | Prior-art result | Finding and recommended wording |
|---|---|---|
| New weak BSD equality for E41/E137 as ordinary mathematics | Kezuka–Zagier, *A Birch–Swinnerton-Dyer dichotomy*, §4, discusses unconditional verification of analytic/algebraic rank equality for conductor ≤500,000, with an identified exceptional rank-four case. | **Not a new rank-equality theorem in traditional number theory.** Research contribution is the **complete formal proof and its reusable methods**. |
| Unqualified worldwide-first Lean rank-two BSD | A public, contemporaneous `MoistGavin` gist dated 2026-12-01 claims Lean rank-two weak BSD for the same E41 curve (conductor 53,792), and a second December 1 gist includes parameter 137. | **Direct overlap exists.** Do not assert uncontested worldwide first without provenance and proof-comparison evidence. Inspect timestamped predecessor sources, transitive dependency graphs, certificate method and authorship. Overlapping terminal statements do not negate independent or method novelty. |
| Exact Farey/Manin-symbol cancellation on 48 Γ0(32) cosets | Classical Manin/modular-symbol theory and Birch–Stevens-type twisting formulas predate this work; public contemporary competitor uses a cusp-word certificate, but its exact dependence/equivalence to this estate's boundary-value proof has not been established. | **Strong candidate for the distinctive method.** Claim an explicit, Lean-checked finite boundary-period certificate for the specified twisting cases; compare exact certificate representation, formal proof chain and discovery algorithm before claiming method priority. |
| Rank-two proof machinery for any E/Q with hypotheses | Classical analytic order and 2-descent arguments; existing Lean arithmetic framework by Michael Stoll includes Mordell–Weil and explicit 2-Selmer descent. | **Potentially valuable synthesis/formal API**, not new general BSD theorem. The bridge/descent theorem requires concrete analytic and descent hypotheses; its achievement is reusable, checked composition. |
| First Lean Jacobi triple product or q-series | Lau–Lee–Ono (arXiv:2607.01544, July 2026) has fully verified Lean proofs of Jacobi triple product and Rogers–Ramanujan identities; ITP 2026 modular foundations also treats Jacobi identities. | **Do not claim first proof of JTP.** The estate's specific finite q-binomial → theta-series → actual E32 Fourier-coefficient linkage is a separate formal application worth comparing. |
| Large-scale exact certificate discovery | Sage/PARI, modular symbols and Tunnell-style congruent-number criteria predate it. This estate reports 37/37, 403/403 and 62/62 sweeps, with exact finite witnesses for several parameters. | **Potentially publishable algorithmic contribution** if independent reproduction, complexity measurements, exhaustive search settings and out-of-sample comparisons confirm it. Correlation is not automatically a general theorem or a new arithmetic criterion. |
| 17 curve-specific proofs plus class transfer | Other December 2026 Lean weak-BSD supplements claim multiple ranks, isogeny classes and class-transfer methods. | **Substantial archive/reproducibility work**, but raw theorem count should not be used as evidence of priority; evaluate independent endpoint proof, coverage and method. |
| E2605 height/Heegner/Selmer/Galois estate | Classical Gross–Zagier–Kolyvagin, modern formal Selmer projects and contemporaneous rank-2 Lean proofs provide partial relevant prior art. | **Distinct ongoing formal research workstream.** The archived transcript reports genuine classes, prime supply, and Kummer theorems, while `H1(E2605)=0` and unrestricted weak BSD remain open. No rank-three BSD close is claimed. |

## Closest direct parallel work: priority and method comparison

**Public item A:** `https://gist.github.com/MoistGavin/72649f5513f3e64f2f6b20aff07e73c3`, *Lean proofs of rank two for all four conductor-53792 curves and computable odd central values*. Search index displays patch date **2026-12-01 01:29:39 -0500** and a E41 cusp-word central-vanishing construction. The index says the analytic rank two conclusion is supported by a Fourier sign-change certificate.

**Public item B:** `https://gist.github.com/MoistGavin/8f53c439aaee153925239ed8ea790925`, *Weak BSD Lean supplement 0019: three rank-two classes, all 12 models, and reusable descent bounds*. This explicitly lists parameter **137** as well as other rank-two isogeny classes.

The public material therefore creates a serious **simultaneous formalization/priority issue**, not a reason to disregard this estate. Both the estate and the listed gists report the same pinned `formal-conjectures` lineage. Differences to test: (a) is E41 central vanishing certified by the same 48-coset period-law identity or by another cusp-word computation? (b) are the second-derivative positivity bounds constructed differently? (c) how does E137 inherit the chain? (d) what are actual Git commit and server receipt times, not merely patch author dates? (e) were dependencies shared through the arena or independent?

Search excerpts for public gists are indexed by web search, but **the gists' full raw sources were not retrieved/replayed in this Stage 2**; treat them as credible public *claims*, not verified competing theorem proofs. The date embedded in a git-format patch need not equal first public posting; reconcile with GitHub Gist creation history.

### Favorable, defensible novelty framing

> We developed a receipt-preserved Lean 4 formalization of curve-specific weak Birch–Swinnerton-Dyer at analytic ranks 0–2, including completed rank-two examples E41 and E137. Its distinctive construction integrates an exact Γ0(32) Farey-period cancellation certificate, certified modular/theta q-expansion relations, a nonzero central second-derivative argument, and explicit rational 2-descent into final FormalConjectures statements. We also designed an exact certificate-discovery engine whose reported finite sweeps agree with independent analytic-rank checks on the tested families. An independent end-to-end replay, formal semantics audit, and comparison against contemporaneous rank-two formalizations are specified before asserting publication priority.

The wording is assertive about what the team built and specific about the technical novelty. It makes no false claim of universal BSD closure, no misleading claim that BSD for E41 is a newly discovered classical theorem, and no unsupported exclusivity claim.

## External sources and relevance

1. **Kezuka and Zagier, *A Birch–Swinnerton-Dyer dichotomy*.** https://people.mpim-bonn.mpg.de/zagier/files/preprints/BSD_Dichotomy.pdf — §4 reports unconditional rank equality for all isogeny classes of conductor ≤ 500,000 except one rank-four curve; it explicitly distinguishes the unresolved finite-Šafarevič–Tate question for rank ≥2. The E41/E137 family is best framed as new *formal proofs*, not new conventional mathematical facts.
2. **Public E41 formalization supplement (MoistGavin).** https://gist.github.com/MoistGavin/72649f5513f3e64f2f6b20aff07e73c3 — direct, contemporaneous endpoint competition.
3. **Public E137/other rank-two Lean supplement.** https://gist.github.com/MoistGavin/8f53c439aaee153925239ed8ea790925 — further direct overlap.
4. **Michael Stoll, Lean elliptic-curve arithmetic.** https://github.com/MichaelStollBayreuth/EllipticCurves — existing sorry-free Mordell–Weil and explicit 2-Selmer foundations. The estate's full analytic-to-arithmetic integration is a distinct deliverable.
5. **Kenny Lau, Seewoo Lee, Ken Ono, *Formalized q-series: The Rogers–Ramanujan Identities and Beyond*, arXiv:2607.01544 (2026).** https://arxiv.org/abs/2607.01544 — prior Lean Jacobi triple product; compare exact theta-series and modular-form application rather than claiming first JTP.
6. **ITP 2026, *From Weierstraß to Dedekind via Jacobi: Formalising Foundations of Modular Forms*.** https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.23/LIPIcs.ITP.2026.23.html — earlier modular/Jacobi formal foundations.
7. **389a1 certified Selmer pipeline (public project).** https://github.com/towre676-cloud/certified-selmer-pipeline — its own README explicitly states end-to-end Lean arithmetic certification is not complete; useful comparator for proof-scope accounting, not an identical end-to-end weak BSD theorem.
8. **Robert L. Miller, *Proving the Birch and Swinnerton-Dyer conjecture for specific elliptic curves of analytic rank zero and one*, arXiv:1010.2431.** https://arxiv.org/abs/1010.2431 — traditional rigorous computational certification at low rank; not a rank-two Lean formalization.
9. **OpenAI, *Exact Birch–Swinnerton-Dyer Formula from Low Selmer Corank* (Oct. 2026).** https://github.com/openai/math/tree/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026 — modern theoretical context, not a replacement for the estate's rank-two machine certificates.

### Search strategy and limits

Search terms used included `Lean proof analytic rank two weak BSD E41 E137`, `formalized Birch Swinnerton Dyer rank two December 2026`, `Lean Jacobi triple product 2026`, `Lean Mordell Weil 2 descent`, `modular symbols certified L value elliptic curves`, `MoistGavin weak BSD supplement 0019`, `certified Selmer 389a1`, and review of mathematical and formal verification repositories. This is a targeted novelty search through **2026-12-02**, not an exhaustive worldwide priority survey. Some direct-gist pages were indexed by search but not accessible to full-source review.

## Decisive further evidence, ranked by scientific value

**1 — Independent final-theorem replay and semantics.** Reconstruct the frozen Lean 4.33.1 + formal-conjectures commit `9097e2f9` + exact Mathlib dependency graph. Run from a clean environment: `E41_weakBSD_final`, `E137_weakBSD_final`, `#print axioms`, and inspect all imported declarations for `sorryAx` or nonstandard axioms. Review the *definition* of `WeakBSD` and link to true curve, true Euler factors, true completed L and actual rational-point group. Keep logs, manifest and commit pins.

**2 — Exact comparative provenance.** Recover dates and hashes of the earliest genuinely accepted Lean files and witnessed successful compiles for E41/E137, separately from later packaging dates. Record independent source commits vs public MoistGavin gist *created_at*, *updated_at* and patch timestamps. Separate mathematical discoveries, theorem formalization, and first public disclosure; do not infer direct copying from overlapping results.

**3 — Isolate the distinctive 48-coset certificate.** Publish a small, auditable standalone theorem illustrating the exact integer table and the transformation from the Farey boundary-sum identity into `L(E41,1)=0`, with the full chain of normalizations. Compare against conventional modular-symbol and public cusp-word methods.

**4 — Turn 403/403 into a reproducible experiment.** Publish sample enumeration, known-predicate baseline, independent PARI/Sage rank verifier version, positive/negative balance, exact certificates, failure policy, compute cost and run logs. Compare to a Tunnell/modular-symbol baseline; test fresh parameters >1000 and preregister success/failure metric. The reported agreement is interesting, but no universal prediction theorem follows from this finite sweep.

**5 — Paper packaging and citation.** A first paper can focus on the rank-two formalization plus reusable exact method, rather than lead with unrestricted BSD. A second algorithms paper can focus on certificate discovery and structural compression; a third, separate research note can catalog E2605 Heegner/Selmer partial mathematics with honest open goals. Preserve cross-agent authorship and source credit.

## Stage 2 verdict

**Substantial original research engineering and potentially original formalization methods: YES, supported by direct estate source.** **Potentially pioneering rank-two Lean integration: YES, subject to independently replayed transitive checks and contemporaneous priority comparison.** **Already-known traditional rank equality for named small curves: YES; formal proof is the new contribution.** **Uniquely first formal rank-two proof worldwide: NOT YET established because December 1 public overlap is explicit.** **Unrestricted BSD solved: NO; the estate preserves the exact open universal theorem obligation.**

The strongest scientific strategy is not to shrink the achievement. It is to preserve its provenance, verify the terminal theorem chain independently and explain precisely what was newly engineered in Lean and in the certificate search. That is a respected, publishable form of novelty.
