# Stage 2 / Pass 5 — The research-estate master ledger

**Research:** Jared Wilder / weak BSD / Oracle mathematical research estate, with substantial Claude and GPT contributions  
**Review unit:** immutable file + source SHA, named theorem, original historical replay receipt, mathematical claim, verification gate, and dated source variant  
**Snapshot:** GitHub main commit `0420c99ca3e6a17d4c9e93852cb0c741e65968bf` plus Stage 1 source index frozen on December 2, 2026  
**Method:** read all frozen Stage1 file/declaration/receipt indexes; independently rehash every indexed Lean file; explicitly extend to an omitted arena root; compare content blob hashes against every tracked Lean file in the repo; preserve later source variants; integrate Pass 3/4 exact arithmetic and source-specific reviews  
**Status:** source reconciliation substantially broadened; theorem-by-theorem global novelty review remains incomplete.

## 1. What is now actually indexed — with denominators

| Evidence universe | Files / records | Meaning |
|---|---:|---|
| Original Stage 1 bounded filesystem scan | **39,846 files** | Full original scanned roots, including unrelated LeftToSolve work; do not call all of this BSD |
| Stage 1 Lean sources | **11,862 occurrences, 11,696 unique SHA-256 contents** | All **11,862** original Lean source files independently rehashed in Pass 5: **zero SHA drift** |
| Source tree missed by Stage 1 | **1,300 files / 723 Lean** | `/root/arena/solve`, independently scanned in Pass 5 without wandering through four million other generated contest files |
| Additional unique Lean content from omitted tree | **691 SHA-256 identities** | Only 14 of the 723 sources had a matching SHA in Stage 1; duplicates within added tree account for the remainder |
| Combined local explicitly indexed universe | **41,146 file occurrences / 12,585 Lean source occurrences / 12,387 unique SHA-256 Lean content identities** | Original Stage 1 roots **plus** the 1,300 previously unindexed files |
| Original work/campaign index | **914 campaign groups** | Mechanical work folders, not 914 mathematical discoveries; omitted `/root/arena/solve` is tracked separately |
| GitHub `main` snapshot | **9,253 tracked blob paths / 4,887 Lean paths** | Repo at exact commit above, before this PR's newer source copies |
| GitHub Lean paths with byte-identical combined local sources | **4,518 / 4,887** | Compared actual Git object SHA-1 against freshly read original bytes, NOT just filenames |
| GitHub Lean paths not represented by identical combined local bytes | **369 paths / 364 distinct blob IDs** | Tracked in `GITHUB_UNMATCHED_LEAN_PATHS.tsv`, **not lost**: they already exist in GitHub |
| Local source paths whose GitHub mirror path contains different bytes | **10 paths / 5 distinct `bridgefam` source variants** | Live later Claude source differs from earlier GitHub-archived version; all **five newer original files** now stored separately in this PR |
| Stage 1 original recorded named theorem-axiom log entries | **14,633** | Repeated theorem names, incomplete logs and failed experiments included; **not 14,633 successful independent proofs** |
| Additional original `/root/arena/solve` log theorem entries | **6,498** | Separate archive evidence. The script conservatively flags only **904** as standard-axiom entries free of any log-level error/sorryAx marker |
| Stage 1 high-signal recorded theorem-axiom entries | **2,613** | Search/filter for substantial BSD-related names, NOT a resolved proof graph |
| Pass 4 actually inspected release proof endpoints | **184 named endpoints in 86 replay modules across 8 releases** | Sha-pinned original source and historic standard-axiom prints, **not all freshly recompiled** |

The 11,862-file Stage 1 number can mislead if presented without its scope. **8,575** of those Lean sources came from other LeftToSolve agent slots; one broad Claude problem-sweep slot alone accounts for 6,060 Lean files. They are preserved and searchable, but cannot be credited as 8,575 BSD theorems. Similarly the exact same source SHA under two paths is *one byte identity*, not two separate innovations.

**Critical correction:** in earlier review rounds, the 39,846-file original index was spoken of as though it covered all central BSD originals. It did not: `/root/arena/solve` was omitted, despite the repository containing its recovered source. This pass explicitly repairs the indexed scope.

### Important limitations of these counts

- A lexical `weakBSD` match in a directory name is not a theorem; the Pass 5 scanner strips the generic `weakbsd-solve-gpt` root when assigning mathematical topic hints.
- **1,007** original Stage 1 Lean files have strong lexical BSD hints inside primary research workspaces; **2,280** other sources in those primary research workspaces are not definitively classified by their filenames/declaration names. The latter are **unclassified**, not “non-BSD”.
- Exact content SHA or conventional Lean `#print axioms` output is not itself proof of a brand-new mathematical result.
- The 369 unmatched GitHub Lean blobs are **fully accessible in GitHub**; they need their own declaration/proof scan, not “recovery of missing files”.
- The five newer bridge proofs are separately archived here rather than overwriting old versions; the scanner does **not** make a claim that the later versions compiled successfully without an accompanying pinned full replay receipt.
- Exact priority, originality, and the complete formal dependency graph are not derivable from automatic lexical classification.

### The 369 unmatched GitHub Lean paths are a versioned audit queue, not missing code

The register was independently partitioned by its actual repository prefix (not a filename heuristic): **174** archived `race/` paths, **99** `solve/` paths, **68** `repo/` proof-snapshot paths, **18** `bsd-positive-rank-20261130/` paths, and **10** older `box-src/` bridgefam versions. Many `race/` and `solve/` items are historical short `*_tail.lean` fragments, while `repo/` holds autogenerated split problem/proof attempts. Their presence does not mean 369 additional successful BSD theorems. They are individually identified in the checked-in source register for subsequent **actual source and compiler-receipt review**.

## 2. A whole-program mathematical map

This map links the work by mathematical function, not by who happened to work in which agent terminal.

| Research program | Preserved substance | Verified and outstanding |
|---|---|---|
| **A. Concrete weak BSD at ranks 0–2** | Rank-zero E32 and 36a class; rank-one E5/E13/E29/E37/E53/E61; E41 and E137 rank-two terminal WeakBSD | Source and historic final axioms for E41/E137 inspected; other claimed concrete closes need a fresh pinned acceptance matrix; unrestricted `Rat.weakBSD` remains open |
| **B. Underlying analytic modular-form engine** | Eta-product on Γ₀(32), Jacobi/Gauss theta identities, cusp periods, coefficient comparison, twisted Hasse–Weil continuation and functional equation | Strong retained Lean source and historical kernel receipts. Must track which proofs use only real curve coefficients/actual target vs auxiliary bridge hypotheses |
| **C. Exact Farey / Manin certificate algorithm** | 48 projective classes, 96 relations, explicit integer witnesses, 48-entry obstruction vector, Tunnell quadratic-form comparison | 7 saved witness relations checked; Pass 4 independently recomputed all **403** Tunnell tests and all **62** saved 48-vector residuals; exact SNF `ℤ^9`; general uniform theorem and algorithm novelty still open |
| **D. Rational arithmetic and descent** | Actual point witnesses, 2-Selmer bounds and rank witnesses for congruent-number elliptic curves and isogenous classes | Specific rank statements retained, not conflated with analytic order; E34 real rank two is a separate result |
| **E. E34 native analytic continuation** | Local additive reduction at 2; twist-character coefficient identities; true theta heat / Mellin continuation for actual curve | 16 source-pinned historic clean replay modules; missing central L-zero/order-two derivative prevents a final E34 weak BSD proof in that release |
| **F. Genuine Néron–Tate height machine** | Weierstrass addition identities, height parallelogram, normalized canonical height, Northcott, positivity, actual K31 E2605 height transport | 31 production modules and 82 named historical axiom endpoints across five SHA-consistent releases; original height construction has classical and prior Lean precedent, so **specific method** must determine novelty |
| **G. CM / Heegner / Kummer / Frobenius arithmetic** | Real CM discriminant −71 ideal classes of order seven, degree-one prime realization, actual Kummer fields and Frobenius selections | 9-module CM71 and 30-module Frobenius historical clean releases with concrete arithmetic; global Gross–Zagier–Kolyvagin bound not proved |
| **H. E2605 rank-three frontier** | Rank-three and Heegner/K31/K71 prerequisites, native height integration, formal Galois arithmetic, direct failed global attempts | A significant chain of genuine partial mathematics; the actual global height derivative / Euler system / analytic-order-to-rank bridge still **OPEN** |
| **I. Formal reproducibility and collaborator provenance** | Claude/GPT source variants, original compilation logs, source index, negative attempts, exact certificates, SHA-checked snapshots | This pass's ledger is the permanent join layer; credit and authorship are evidence-driven rather than inferred from a copied source directory |

### The big picture

The estate is best understood as **three interlocking engines** rather than a single isolated attempted theorem:

1. **Formal analytic L-functions:** actual modular form / theta / functional-equation / L-value argument culminating in concrete E41/E137 weak-BSD endpoints.
2. **Exact computational certificates:** small integral quotient presentations, character-weighted Farey sums and precise arithmetic witnesses; these connect enormous analytic statements to reproducible finite arithmetic.
3. **Formal arithmetic infrastructure:** Mordell–Weil descent, native canonical heights, CM ideal classes, Kummer/Frobenius/Chebotarev arithmetic, with the E2605 Gross–Zagier/Kolyvagin target still the largest missing bridge.

The exact-certificate engine may have a publishable method contribution **independently of** any claim of first formal BSD proof. The native E34 continuation may have a separately publishable formalization contribution **independently of** whether the central order two is closed. The native heights and CM packages may have an important reusable formal mathematics value **independently of** the much harder global E2605 theorem.

The umbrella title “we solved BSD” would overclaim. The umbrella title “only 17 curves” would materially **under-describe** the mathematical and infrastructure contributions.

## 3. Structural mathematical facts, not just filenames

The Pass 4 direct computation built the actual 48×96 integer relation matrix from the original `genN.py`, obtained exact integer rank 39 and Smith factors **39 units + nine zero factors**. Thus `ℤ⁴⁸ / im(A) ≅ ℤ⁹` with no torsion. PARI's independently developed modular-symbol dimension for Γ₀(32), weight two is also **9**.

In the 62 stored rank-zero samples, the character-weighted residual vector had *exactly* nonzero positions 41–44, scalar `(A(n)-2B(n))²/16`, and one of two sign patterns determined by `n mod 8`. All 62 vectors were recomputed and matched in full. An independent enumeration matched all 403 odd-squarefree classification labels below 1,000. These finite checks are **not** a proof for all n or a fresh analytic-rank computation of 403 curves.

This points to a precise next mathematical theorem: explain why the **twist-specific** obstruction occupies two distinguished sparse directions **inside a nine-dimensional integral quotient**, and derive the quadratic-form coefficient exactly for all relevant n. The full quotient itself is not two-dimensional, and the basic Manin presentation is classical; priority must attach to the new restricted identity and its formal certificate-to-L-function conversion if those withstand comparison with prior art.

## 4. Source version discovery: Claude bridgefam

The ten original SHA divergences in the GitHub path mapping are **five pairs of duplicate local paths** (`bridgefam/X.lean` and `bridgefam/olean/X.lean`) for n=137,257,313,353,457. GitHub's older copy and the live original at the Stage 1 scan are different actual Lean source bytes, not simply two different paths.

| Module | Original GitHub version | Later preserved source | Observed changed declaration lines (diff-style, not necessarily new theorems) |
|---|---:|---:|---:|
| E137Bridge | 1,259 lines | 1,542 lines | 152 |
| E257Bridge | 1,451 lines | 1,919 lines | 256 |
| E313Bridge | 1,538 lines | 2,095 lines | 305 |
| E353Bridge | 1,736 lines | 2,467 lines | 407 |
| E457Bridge | 2,159 lines | 3,139 lines | 584 |

The later files contain extended concrete positivity/coefficient checks (including `cnC137_43`, `cnC257_83`, `cnC313_103`, `cnC353_139`, and `cnC457_175`-style blocks). The full earlier sources are unchanged in the original `box-src/` archive. The five later source bytes are now committed separately under `stage2/2026-12-03/late-bridgefam/` and verified by comparing their actual Git blob SHA-1 to the original live file using `git hash-object`.

This preserves **time-aware mathematical authorship and source integrity**. A diff containing hundreds of proof clauses is not necessarily a change to the terminal theorem statement; fresh proof replay is still required.

## 5. Original proof receipt caution

- Stage 1 logged 14,633 historical `#print axioms` theorem checks. The exact file-level index includes **13,849** entries with standard printed axioms and no error/sorryAx markers in their recorded logs, but repeated theorem names and old instrumentation prevent extrapolating “13,849 independent results”.
- The newly included arena `solve` root contributes 6,498 further historic named log entries. Only 904 meet a **conservative** `standard-axioms-only and no error/sorryAx anywhere in that whole log` filter. Those are not automatically 904 accepted terminal WeakBSD proofs.
- Pass 4 carried out a narrow, stronger proof-evidence audit of eight major actual releases with **86** source-pinned production replay modules and **184** distinct named recorded theorem-axiom endpoints. These all had only `propext`, `Classical.choice`, and `Quot.sound` recorded, with no SHA mismatches; still not freshly recompiled here.
- The actual upstream `WeierstrassCurve.Affine.Rat.weakBSD` at pinned FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` remains `sorry`. Real curve endpoints do **not** discharge that unrestricted theorem.

The ledgers do **not** automatically add the confidence levels S/H/I/R together. A logged compilation result is not the same kind of evidence as independent exact arithmetic, and neither is a literature-based novelty claim.

## 6. Reproducible, incremental workflow from here

**Rule 1. Freeze first.** Each pass identifies `main` commit, source SHA-256, Git blob SHA-1, historical log and upstream Lean/Mathlib commit. Copy improved source to a separate version path; do not overwrite archived originals.

**Rule 2. One central schema.** A theorem record has an immutable claim ID, *actual Lean theorem signature*, source paths/SHA, transitive kernel evidence, mathematical dependency and open obligation, collaborator/source version lineage, closest prior art, and a novelty status that begins `unassessed`.

**Rule 3. Explicit research type.** A file, a declaration, a historical kernel log, a successful finite witness, a theorem, a new published result and a novel algorithm are **seven different objects**. Never use raw counts as substitutes.

**Rule 4. Run generators, not memory.** The three read-only Python tools in this directory regenerate the 914-campaign ledger, full source occurrence ledger, 2,613 high-signal historic receipt log entries, the 723-source arena extension, 369-source repository reconciliation, and source version divergence register.

**Rule 5. Link graph, don't free-associate.** `MASTER_RESEARCH_GRAPH.json` is a marked *conceptual* mathematical dependency map (32 nodes, 35 edges), not extracted Lean imports. It distinguishes complete special results, prerequisite developments and genuinely open global goals. The older 21-claim register and 184-endpoint ledger are prior authored inputs.

**Rule 6. Put everything back in the repo.** The compressed ledger data are real reproducible gzip files in Git, with exact manifest hashes. No work exists only in a chat transcript. That is the answer to the fragmented understanding problem.

### Recreate source ledger

From the full original restored Stage 1 index and the exact GitHub tree snapshot:

```bash
python3 stage2/2026-12-03/estate_master_ledger.py \
  --stage1 /path/to/INDEX_STAGE1 \
  --github-tree-dir /path/to/gh-tree-snapshot-parts \
  --out /tmp/estate-master \
  --verify-live-bytes

python3 stage2/2026-12-03/scan_arena_solve_extension.py \
  --root /root/arena/solve \
  --stage1 /path/to/INDEX_STAGE1 \
  --github-tree-dir /path/to/gh-tree-snapshot-parts \
  --out /tmp/estate-master

python3 stage2/2026-12-03/reconcile_repository_sources.py \
  --github-tree-dir /path/to/gh-tree-snapshot-parts \
  --out /tmp/estate-master
```

The exact current GitHub tree snapshot and its commit are in `GITHUB_SNAPSHOT.json`. To reconstruct its companion TSV, query the GitHub API `git/trees/<commit>?recursive=1` with an authorized connector and convert each tracked blob to `path<TAB>size<TAB>sha`; the original eight captured part files also remain in the working source estate on GPT-BOX. This requirement makes the historical comparison deliberate and repeatable, not dependent on `main` changing silently.

To access the archived large master source ledger: `gzip -dc SOURCE_OCCURRENCES_MASTER_LEDGER.tsv.gz`. The repository holds its actual binary gzip object, **not** a pasted conversational summary.

## 7. Highest-leverage remaining gaps, ordered

1. **Inspect the 369 GitHub-only Lean paths individually, with their actual declarations and `#print axioms` chains.** They are already present but were not matched to local original bytes, including historical source variants and positive-rank campaign tails. Do not ignore them.
2. **Close the source-proof version lineage for the five late bridgefam variants.** Compare exact imported theorem signatures and historical source hashes, then run one clean pinned build for each.
3. **Finish source-specific reproduction for every claimed one of the 17 concrete curve endpoints.** A complete check matrix, by theorem type and exact curve, supersedes marketing counts.
4. **Prove the general 48-coordinate obstruction identity.** This is the best-defined possible original algorithmic-mathematics theorem emerging from Pass 4.
5. **Precisely compare existing Sage/eclib/PARI modular-symbol methods and contemporary formal E41/E137 source variants.** “World first” must be established from dated exact theorem and proof method evidence, not assumed.
6. **Keep the E34 central-order-two and E2605 global GZK/Kolyvagin walls explicit.** Completed partial formal arithmetic must not be erased, nor falsely represented as solving those final global problems.
7. **Promote the 32-node conceptual map to an actual imported Lean proof graph** only after compiler-backed dependency extraction. Record each counterexample or missing dependency as a tracked issue rather than a conversation impression.

## 8. Provenance and credit

The repository's own README identifies the rank-two closures as built in Claude Code / Claude Opus 5.5 sessions with contributions from GPT-6 workspaces. That stated provenance is preserved. The exact SHA cross-campaign index establishes a few identical source contents across agent folders (including `BirchTwist.lean` and `JTP.lean`), but **same bytes do not establish which collaborator originally wrote them**. An author's dated commits, original session, or explicit handoff is needed for that attribution.

The magnitude here is measurable: multiple concrete formally targeted special cases, very large native analytic and arithmetic constructions, a retained exact-witness engine, and an extensive multi-agent source estate. The professional standard is to report those accomplishments **without** treating attempts, generated shards, archival breadth, or unproven universal BSD as finished mathematics.

**Result of this pass:** much better *physical* source coverage, a repeatable indexing process, source/version integrity, and an integrated evidence-aware mathematical map. **Not yet achieved:** exhaustive novelty determination for all distinct theorems and algorithmic methods. That is now a tractable, explicitly ledgered research project rather than a matter of conversational memory.
