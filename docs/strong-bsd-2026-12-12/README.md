# Strong BSD · December 12, 2026

This inventory extends the December 11 strong-BSD vault using the session export `BSD-session-f196e04a-latest.zip`.

**Source archive SHA-256:** `0f8bcc0b3326353a4cd1b2ec9422eeb87045c126d73f356201d7f6046feea512`

The archive holds 6,829 members, 48,716 main-transcript records and 738 byte-distinct Lean source snapshots from the indexed Lean paths. The original transcript and latest source snapshots are in the separate session export. This page registers their source paths and fingerprints; the source archive itself has not been copied into this repository in this update.

## Completed mathematical developments

- The 62-declaration strong-BSD tower: [source](../../solve/strongbsd/tower/Tower.lean), [receipt](../../solve/strongbsd/tower/Tower.log).
- Five dedicated Sha/cohomology modules: 638 lines, 29 selected individually axiom-reported declarations. Continuous crossed homomorphisms, the quotient by principal cocycles, torsion-class lifting, Kummer theory, and Galois orbits.
- Five integrated division-polynomial and elliptic multiplication modules: 2,295 lines, 257 theorem/lemma declarations, with archived clean compiler runs. Credit to upstream PRs 13782 and 41197.
- Eight-thousand-seven-hundred-and-twelve-job successful build of the imported Mordell–Weil development (archive path `workspace/tasks/butsthzjo.output`).
- 96 distinct declaration names with standard-foundation axiom reports in filtered error-free logs (including definitions; no claim that these are additional to the historical vault count).
- A deeper declaration inventory indexes 770 entries: 359 standalone declarations, 344 advanced proof-local facts, 60 earlier congruent-number declarations, and 7 top-level advanced declarations. These are source entries of mixed verification status.
- The E5 proof is part of the historical weak-BSD corpus: 14,107 source lines, 851 indexed theorem/lemma declarations, 65 distinct standard-axiom reports and a final unconditional weak-BSD receipt. [Source](../../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) · [Compiler output](../../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out).

## Source fingerprints

All paths in the following table are relative to the uploaded session archive's `receipts/oracle/evidence/solve-fullbsd-20261210/` directory, except as noted. The Tower source and log are also represented in the existing repository.

| File | Lines | SHA-256 |
|---|---:|---|
| Tower.lean | 1313 | `8ed56e5284f384e6869a866eb002b38a756c6d3847e6bf18751bdd6178699a01` |
| tower22.log | 362 | `9cf4fff5043a88db61bffd0da6223cb185c47d9c83020896c215ad0566f8f125` |
| ShaH1.lean | 176 | `5f6d1edc2ec630e397ec702ef05c16acfc0fceed629724583a13c6d726e27a3f` |
| ShaH1Class.lean | 88 | `8372fb6ae7e43c4a9c1eacb94f38b2dc93c1f19751ef789a2d9b3b913a33d339` |
| ShaJoin.lean | 166 | `325e73179f42cd9a313adb0e7facf0841d7ee3132e295d35cc58d1e4087afc92` |
| ShaKummer2.lean | 127 | `9f77d25dd6b00facf4eaa6196f5f09ea51644bbdc5cbcf320c0b66acc94ac2a9` |
| ShaOrbit.lean | 81 | `83648b283f6121eac3331c0456062fc2a9a438a925d9bb66697b521635c7bca0` |
| EDSPR.lean | 1347 | `7e86a1eb5023c5f6445d1acda5a77c1f47da3a146daf8936c7096b71e940715c` |
| ZS1.lean | 322 | `0c178ec0d3390d818005b9f52e31ec5b3ff559b61f1008a0f1b76bce123b6987` |
| ZS2.lean | 337 | `ac6c935db15883ea32fa588a0c3d5d64c7fd58896228fff0733513ab16db25a1` |
| ZSP.lean | 15 | `8ef29729251d6165fb201bdb8d4db03ec20923c27e96837172c94013c2116fdb` |
| ZSMUL.lean | 274 | `f5c2b1f5171c8dbb826888aefd0fa9fe48f19ada6938f55488793832f9c1ed3c` |
| TB15_284Q4_fullBSD_Q.lean | 2372 | `490cc05944909b7f72f50a1a89cb1c8a1cac8cc35e6502d5599557f2dc719922` |
| TB15_284Q4_fullBSD_Q.fire.log | 1190 | `945e0607524f180adfd23d1f5f6be1f6d84e5aff0dda6cc558b97a39160a146c` |

## Advanced all-prime descent

The latest strong-BSD source preserves the unrestricted theorem target. The following source intervals identify independently useful developments; a lack of local compiler diagnostics is an extraction lead, while a standalone axiom report establishes a declaration's recorded foundation status.

| Source lines | Development |
|---|---|
| 44–183 | Trace/rank of idempotents, modular trace, coprime element, and general discriminant valuation bound |
| 277–711 | Arbitrary-prime point divisibility over the algebraic closure |
| 386–522 | Division-polynomial common-root exclusion |
| 712–720 | Torsion-valued cohomology lifting |
| 753–835 | Finiteness of prime-torsion points |
| 863–927 | Cocycle kernel fields and their degree bounds |
| 934–2146 | Ramification control and local decomposition |
| 2147–2184 | Discriminant bound from ramification support |
| 2213–2241 | Finite-order torsion induction |
| 2249–2372 | Rank and exact leading-term branch |

The top-level auxiliary candidates are `trace_idem_local_aux`, `zmod_rank_ne_zero_aux`, `idem_rank_zero_aux`, `trace_idem_mod_aux`, `coprime_elem_aux`, and `discr_factorization_le_serre`.

The earlier congruent-number campaign in the session includes a general 2-adic doubling law, infinite-order proof for $(-4,6)$ on $E_5$, a general finitely generated abelian-group bound $2^{\mathrm{rank}(M)}|T_2|\le |M/2M|$, and square-class descent identities.

See the [detailed declaration and receipt inventory](SESSION_INVENTORY.md) for individual evidence. It is an offline inventory of the source archive. Independent Lean replay and global deduplication are separate operations.

## Source-preservation package

An import-ready, byte-deduplicated package of the December 12 session has been built and validated against its original source archive: **4,436 original source/receipt paths and 2,082 distinct file contents**, including all 738 distinct Lean snapshots. Its per-file manifest maps every included original path to its preserved file and SHA-256. It also contains the original 770-entry and 851-entry CSV indexes, along with the detailed axiom ledger.

The package excludes raw session transcripts, runtime state and unrelated temporary files. Its integrity and import destination are recorded in [IMPORT_MANIFEST.json](IMPORT_MANIFEST.json). The ZIP has been prepared separately; it has not yet been copied into this repository. Its root is a repository-relative tree under `solve/strongbsd/session-2026-12-12/`.

## Second-pass vault recovery

The December 12 strong-BSD branch already preserved a newer whole-proof generation. Its complete original Git tree has now been brought onto main: [TB15_285R1 source](../../solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.lean), [compiler log](../../solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.fire.log), [608 proof shots and logs](../../solve/strongbsd/fullbsd-20261212/all-shots.tar.gz), and [proof-state ledger](../../solve/strongbsd/fullbsd-20261212/STATE.md). The four additional Sha modules and their receipts from PR #25 are now directly under [sha/](../../solve/strongbsd/sha). This supersedes the earlier snapshot as the latest vaulted whole proof; the earlier session ZIP inventory remains a separate preserved record.

The broader mathematical research stack is now indexed in the [research atlas](../RESEARCH_ATLAS.md).
