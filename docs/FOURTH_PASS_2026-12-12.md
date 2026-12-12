# Fourth-pass consolidation · December 12, 2026

This pass reconstructs the original theorem counter, adds direct declaration-level indexes for the newer releases, and exposes selected exact theorem statements.

## Historical receipts

The compressed ledgers were decoded and parsed directly from the repository. The Stage 1 and arena records contain 14,633 and 6,498 rows, respectively. Their union has 12,010 distinct declaration names, of which 11,432 have at least one standard-only print in an unflagged log. This exactly reproduces the original historical counter. The high-signal 2,613-row subset is separately indexed and not added again.

[Historical receipt index](receipt-index/README.md) · [Machine-readable summary](receipt-index/SUMMARY.json)

## Direct release audit

Read 210 selected module/replay logs from the fourteen later releases, tower and Sha vault; 209 contain axiom prints. The 556 parsed rows contain 549 distinct names (459 from the fourteen research releases, 62 from the Tower log and 28 from the five directly retrieved Sha logs). All printed axiom sets are subsets of the three standard foundations and no compiler-error markers were detected in the scanned logs. All source and log locators in the direct register were verified against the Git tree, including exact log blob identities.

The fourteen later release-specific counts agree with the archived package counts. The E34 release contributes 115 distinct names. Seven repeated prints are retained in the machine-readable register but counted once per release.

[Direct register](receipt-index/DIRECT_RELEASES.md) · [Raw index](receipt-index/RELEASE_RECEIPTS.tsv) · [Summary](receipt-index/RELEASE_SUMMARY.json) · [Selected theorem statements](SELECTED_THEOREMS.md)

At commit `8f270475343eef6d06ea74ff6b8ed5d6f01111ff`, 535 distinct file and directory link destinations from the README, atlas and direct register were checked; none were missing. The regeneration script is included; it was not run in a locally cloned repository during this pass. The connector-based reconstruction produced the actual committed register.

## Source preservation boundary

The original 28.5 MB source-preservation package remains separately available. All five compute-box connections attempted and the desktop tunnel were unavailable during this pass. Searches for the five session elliptic multiplication modules in the connected repository did not recover them as separate tracked sources. Their independent import is therefore still outstanding. No full Lean rebuild or new mathematical proof is claimed, and no archived mathematical source was deleted or altered.
