# The whole strong-BSD record, 21–26 December 2026

This folder brings into the vault every file that the strong-BSD win rows of the VVC ledger cite.
- **Before this folder:** a census of the 721 strong-BSD win rows across all sessions found 306 that were neither in
  this repository nor told on its front page ([CENSUS-before.txt](CENSUS-before.txt)).
- **With it:** 626 of the 721 rows are vaulted, and 83 are neither vaulted nor told ([CENSUS-after.txt](CENSUS-after.txt)).
- **The 89 left:** they cite library module names, or files that were never saved to disk.
- **The census script** is [census.py](census.py).

Every path below mirrors its place in the campaign folder `oracle/evidence/solve-strongbsd-20261221/` of the main
repository:

| Path | What it holds |
|---|---|
| `LC*_fullBSD_Q.lean`, `LC/` | The LC line (session 615217b5): whole-proof heads LC22a → LC67a, at 1 kernel error, and the private-tree lemma files, among them `LCLib_ratio.lean` (`symbol_plus_rat`) and `LCLib_cal.lean` (`LC_curve_calibrated_all`) |
| `SOLVE7_*_fullBSD_Q.lean` | The SOLVE7 line (session 51cd1dee): the rank-0 period comparison built a second way, up to SOLVE7_36 |
| `OM184*` … `OM216*` | The obligation graph after OM183n (session a882bdba): down to OM216a, four named statements |
| `S5_*` | The S5 equivalence and period files the rows cite |
| `fullbsd-20261210/` | The earlier strong-BSD campaign (session f196e04a, 10–11 December): the TB and PC heads and the elliptic-divisibility files its rows cite |
| `logs/` | The kernel log of every head and lemma here |
| `WIN-DOCS/` | Each session's own deep record of its wins, with theorems, ledger keys and Backblaze locations |

Every file is listed with its sha256 in [SHA256SUMS](SHA256SUMS).
