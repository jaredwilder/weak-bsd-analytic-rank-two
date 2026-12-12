# Repository consolidation — second pass

Date: 2026-12-12

The second pass recovered the December 3–5 stacked research releases and December 12 strong-BSD vault from their original Git branches. The following tree objects were inserted without changing their contents:

| Destination | Original Git tree |
|---|---|
| evidence/ | 75ed02e7e1e8d691fb56b41bc79a79545bd546f2 |
| stage2/2026-12-03/ | e59ab99388a70437b049ee6f777a5fa4c54754de |
| solve/strongbsd/sha/ | 10b789fd55aba3627fd6f4d13bfa0d5bd3a5e0e1 |
| solve/strongbsd/fullbsd-20261212/ | f6d0c3d297d42a30454aacb912346b98303ab814 |

All four tree identities were read back from main after commit 3f497c621a9f8130c828badcbdf71114a4af8097 and matched. The research evidence tree contains 539 files, 203 .lean sources, 226 .log files, and 14 release READMEs. The recursive Git tree listing was not truncated.

Relative file and directory links in the front page and research atlas at that commit were resolved against Git tree listings: 121 distinct actual destinations were present, zero missing (one regex false positive from a displayed formula was excluded). All fourteen package READMEs were present.

The stacked research branch's older oracle tree differs from the main oracle tree only in an earlier README and one empty historical log; the main versions were kept. The existing original branches, historical README and all existing proof sources were retained.

The additional uploaded session ZIP remains separate from the GitHub archive. The existing December 12 vault independently preserves 608 whole-proof shots and logs, the latest TB15_285R1 source and compiler output, and its build tools. The source-deduplicated import bundle registered in the December 12 inventory is still a separate artifact.
