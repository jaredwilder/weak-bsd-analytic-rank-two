# Recovered 36a and companion compiler receipts

The four files here are original content-addressed Git blobs, copied without rewriting bytes from the December 1 Cowboy ledger. The original source of `class36_weakBSD` has the same Git blob identity as the archived `class36_close2.lean` object.

| Named copy | Original SHA-256 object name | Git blob ID |
|---|---|---|
| [class36_close2.log](class36_close2.log) | `b326dd3ac416367da8b651a230d4a86be13697042dbb7633fe9526b73152e3ee` | `c2511ff931a473f90ba5783026e225afb3806575` |
| [c36class.log](c36class.log) | `ea12e724338cfbe2ed3b0ab9b8b3c517cbaead875ad0a17a9e5580ae558e6af3` | `40ec6cfb763806597df797f6554e2812b2fa79d7` |
| [c27_close.log](c27_close.log) | `f49455f4b8149cfbb032e86fbde2fa570c2ac196f0b19c3ffcc4c2620df8b775` | `0440aafe00c89c86a625959daf6bc023eea9fc57` |
| [c36_close.log](c36_close.log) | `b02173dc122995f06a3efabf20eb6e7ff9efa2f4d33c97b8414213a751625438` | `2053626e4afe346553d74770e2d513238c7ac73a` |

Both class36 logs directly report `'class36_weakBSD' depends on axioms: [propext, Classical.choice, Quot.sound]` and contain zero compiler errors. The C27 and C36 final declarations likewise have direct standard-axiom prints and no compiler errors. The second class log also prints `weakBSD_of_36_class` with the standard foundations. These are original archived logs, not newly executed Lean runs.

[Original class proof](../../../oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) · [Receipt index](../../../oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/work/shared/weakbsd-solve-gpt/cowboy-ledger-20261201/RECEIPTS.jsonl) · [Source index](../../../oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/work/shared/weakbsd-solve-gpt/cowboy-ledger-20261201/FILES.jsonl).
