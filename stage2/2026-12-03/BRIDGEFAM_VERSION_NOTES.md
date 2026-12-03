# Five later Claude bridgefam sources — separate version provenance

The original repository-archived versions in `oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/claude-solve/bridgefam/` are **not overwritten**.

Pass 5 compared the content of those existing files to the original `/root/claude-solve/bridgefam/` sources (which were included in frozen Stage1). At the source-identity level, five later variants differ, and their duplicates under `bridgefam/olean/` account for the original ten path divergences. The later sources are preserved byte-for-byte in [late-bridgefam/](late-bridgefam/).

| Filename | Original GitHub Git blob | Later Git blob in this PR | Later original SHA-256 | Original/later line count |
|---|---|---|---|---|
| E137Bridge.lean | `93eb329264fe88035515a687012910e5f75078dc` | `b9048eb559132aed03a4885bac06ae388560671b` | `0fbb6b656ef6b7034a5d4d637338c90ef0438ff61118a5521c1142273447eb22` | 1259 / 1542 |
| E257Bridge.lean | `523638bfeb556f7bb8f84882aecd51b6c44925c5` | `187e85979b992efc07eda7df24d8d6654cc56ce0` | `59d51d1304db36da75dc62555f1cc9b872e1ac28e23fe77e23f8c83c56955b4e` | 1451 / 1919 |
| E313Bridge.lean | `189039d68af68b595813d6352254479055ed58a6` | `65540b10653e75b3827859fe0ffec3b07c0d029e` | `9bb9e5f3c60c0bdfd4418f0af21373dc84b5fbe53140f2007137bc8f7ed2b3db` | 1538 / 2095 |
| E353Bridge.lean | `070e1d58ad64e201084b221a614cb9335a3b485b` | `ea2d412c2f3b04d28bc91cf58528920e740d95a7` | `880eb5698c7bc0d901416f2fd3fc8512e7f948bb944f5d5f5ba5e44b2e45b4ec` | 1736 / 2467 |
| E457Bridge.lean | `37a70ba0536015809bcc23a82a51523721bb35d9` | `fcb2f626dedf215bb6450b8279551964b0c0e979` | `c134442bff47e85e91f89848facdb56ed1e6b5c3b5e5fb07d350567740b386c4` | 2159 / 3139 |

The additional code mainly includes extended finite coefficient/positivity theorem blocks. An approximate line-oriented diff detects 152, 256, 305, 407, and 584 new or changed theorem-definition lines respectively. These counts **do not** assert independent newly accepted theorems.

All five later Git blob hashes were checked against `git hash-object` on the original byte streams, **5/5 exact matches**. A separate clean pinned Lean rebuild and exact import-graph comparison are still required before connecting any particular later source statement to an accepted terminal WeakBSD theorem. Do not equate archive chronology with formal authorship precedence.
