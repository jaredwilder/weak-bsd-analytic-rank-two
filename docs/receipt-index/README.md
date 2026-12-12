# Searchable historical proof-receipt index

The fourth-pass audit decoded the three existing compressed receipt ledgers from Git and normalized their original records into searchable TSVs. This is a navigation layer, retaining historical log flags and distinct source/receipt locators. It does not rerun Lean or treat names as theorem identities.

| Index | Rows | Standard-only prints in unflagged logs | Archive log locators |
|---|---:|---:|---:|
| [stage1](STAGE1_RECEIPTS.tsv) | 14633 | 13849 | 0 |
| [high_signal](HIGH_SIGNAL_RECEIPTS.tsv) | 2613 | 2443 | 0 |
| [arena](ARENA_RECEIPTS.tsv) | 6498 | 904 | 1257 |

[Theorem-name index](THEOREM_NAMES.tsv) · [Machine-readable summary](SUMMARY.json)

The Stage 1 and arena tables are distinct historical source scopes; the high-signal table is a selected view of Stage 1 and is not additive. The combined name index has 12010 names, of which 11432 have at least one standard-foundation report in a log without the recorded error or sorryAx flags. 89 names have both a clean report and a nonstandard report in different records. All records are retained, including negative attempts.

A content-hash object locator refers to the original archived object named by the SHA-256 in the ledger. A path match is only a navigation candidate; the original path and hash are retained and source/receipt revision identity must be checked before inferring a proof closure. Empty locator means no direct match was found in the baseline Git tree.

The Stage 1 scope includes other LeftToSolve work; the count is not an exclusive BSD theorem count. The BSD-specific [curve register](../CURVE_RECEIPTS.md), [foundational release register](../FOUNDATIONAL_RELEASES.md), and [research atlas](../RESEARCH_ATLAS.md) give the mathematical classification.

Original compressed records: [Stage 1](../../stage1/2026-12-02/index/HISTORICAL_AXIOM_PRINTS.tsv.gz) · [High-signal subset](../../stage2/2026-12-03/RECEIPT_HIGH_SIGNAL_LEDGER.tsv.gz) · [Arena extension](../../stage2/2026-12-03/ARENA_SOLVE_ADDITIONAL_REPLAY_ENTRIES.tsv.gz).

## Direct later releases

[549-name direct module-log register](DIRECT_RELEASES.md) · [Selected theorem signatures](../SELECTED_THEOREMS.md) · [Fourth-pass integrity report](../FOURTH_PASS_2026-12-12.md).
