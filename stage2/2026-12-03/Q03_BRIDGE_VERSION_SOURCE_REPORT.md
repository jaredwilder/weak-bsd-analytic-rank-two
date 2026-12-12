# Q03 — old versus later Claude bridge-family source comparison

This report compares **declaration names and approximate header text** of byte-pinned GitHub versions, not full elaborated Lean types and not freshly replayed kernel proofs. `sorry` counts are raw lexical tokens and may include comments. A preserved name/header is **not** evidence its proof body stayed unchanged. Old versions are not overwritten.

| Module | New declaration names | Removed names | Changed header heuristics | Raw `sorry` tokens old→late |
|---|---:|---:|---:|---:|
| E137Bridge | 153 | 0 | 1 | 0 → 0 |
| E257Bridge | 257 | 0 | 1 | 0 → 0 |
| E313Bridge | 306 | 0 | 1 | 0 → 0 |
| E353Bridge | 408 | 0 | 1 | 0 → 0 |
| E457Bridge | 585 | 0 | 1 | 0 → 0 |

## E137Bridge

Old Git blob: `93eb329264fe88035515a687012910e5f75078dc`; late Git blob: `b9048eb559132aed03a4885bac06ae388560671b`.

**New named declarations (first 35):** `def cand` (line 810), `def hcS` (line 813), `theorem filt_eq` (line 817), `theorem hcF_eq_hcS` (line 835), `theorem of_chunk` (line 841), `theorem cv137_1` (line 871), `theorem cv137_9` (line 872), `theorem cv137_13` (line 873), `theorem cv137_25` (line 874), `theorem cv137_37` (line 875), `theorem cv137_41` (line 876), `theorem cv137_45` (line 877), `theorem cv137_49` (line 878), `theorem cv137_53` (line 879), `theorem cv137_61` (line 880), `theorem cv137_65` (line 881), `theorem cv137_73` (line 882), `theorem cv137_89` (line 883), `theorem cv137_97` (line 884), `theorem cv137_101` (line 885), `theorem cv137_121` (line 886), `theorem cv137_125` (line 887), `theorem cv137_149` (line 888), `theorem cv137_153` (line 889), `theorem cv137_157` (line 890), `theorem cv137_173` (line 891), `theorem cv137_181` (line 892), `theorem cv137_185` (line 893), `theorem cv137_193` (line 894), `theorem cv137_197` (line 895), `theorem cv137_205` (line 896), `theorem cv137_221` (line 897), `theorem cv137_229` (line 898), `theorem cv137_233` (line 899), `theorem cv137_245` (line 900) (plus 118 more; see full source).

**Removed named declarations:** none.

**Approximate changed headers (first 15):** `theorem cn1370`.

## E257Bridge

Old Git blob: `523638bfeb556f7bb8f84882aecd51b6c44925c5`; late Git blob: `187e85979b992efc07eda7df24d8d6654cc56ce0`.

**New named declarations (first 35):** `def cand` (line 810), `def hcS` (line 813), `theorem filt_eq` (line 817), `theorem hcF_eq_hcS` (line 835), `theorem of_chunk` (line 841), `theorem cv257_1` (line 871), `theorem cv257_9` (line 872), `theorem cv257_25` (line 873), `theorem cv257_29` (line 874), `theorem cv257_41` (line 875), `theorem cv257_45` (line 876), `theorem cv257_49` (line 877), `theorem cv257_53` (line 878), `theorem cv257_61` (line 879), `theorem cv257_73` (line 880), `theorem cv257_97` (line 881), `theorem cv257_109` (line 882), `theorem cv257_113` (line 883), `theorem cv257_117` (line 884), `theorem cv257_121` (line 885), `theorem cv257_125` (line 886), `theorem cv257_137` (line 887), `theorem cv257_145` (line 888), `theorem cv257_149` (line 889), `theorem cv257_153` (line 890), `theorem cv257_173` (line 891), `theorem cv257_193` (line 892), `theorem cv257_197` (line 893), `theorem cv257_205` (line 894), `theorem cv257_229` (line 895), `theorem cv257_233` (line 896), `theorem cv257_241` (line 897), `theorem cv257_245` (line 898), `theorem cv257_265` (line 899), `theorem cv257_281` (line 900) (plus 222 more; see full source).

**Removed named declarations:** none.

**Approximate changed headers (first 15):** `theorem cn2570`.

## E313Bridge

Old Git blob: `189039d68af68b595813d6352254479055ed58a6`; late Git blob: `65540b10653e75b3827859fe0ffec3b07c0d029e`.

**New named declarations (first 35):** `def cand` (line 810), `def hcS` (line 813), `theorem filt_eq` (line 817), `theorem hcF_eq_hcS` (line 835), `theorem of_chunk` (line 841), `theorem cv313_1` (line 871), `theorem cv313_9` (line 872), `theorem cv313_17` (line 873), `theorem cv313_25` (line 874), `theorem cv313_29` (line 875), `theorem cv313_41` (line 876), `theorem cv313_45` (line 877), `theorem cv313_49` (line 878), `theorem cv313_53` (line 879), `theorem cv313_85` (line 880), `theorem cv313_89` (line 881), `theorem cv313_109` (line 882), `theorem cv313_113` (line 883), `theorem cv313_117` (line 884), `theorem cv313_121` (line 885), `theorem cv313_125` (line 886), `theorem cv313_137` (line 887), `theorem cv313_145` (line 888), `theorem cv313_149` (line 889), `theorem cv313_173` (line 890), `theorem cv313_181` (line 891), `theorem cv313_197` (line 892), `theorem cv313_205` (line 893), `theorem cv313_221` (line 894), `theorem cv313_229` (line 895), `theorem cv313_233` (line 896), `theorem cv313_241` (line 897), `theorem cv313_245` (line 898), `theorem cv313_257` (line 899), `theorem cv313_265` (line 900) (plus 271 more; see full source).

**Removed named declarations:** none.

**Approximate changed headers (first 15):** `theorem cn3130`.

## E353Bridge

Old Git blob: `070e1d58ad64e201084b221a614cb9335a3b485b`; late Git blob: `ea2d412c2f3b04d28bc91cf58528920e740d95a7`.

**New named declarations (first 35):** `def cand` (line 810), `def hcS` (line 813), `theorem filt_eq` (line 817), `theorem hcF_eq_hcS` (line 835), `theorem of_chunk` (line 841), `theorem cv353_1` (line 871), `theorem cv353_9` (line 872), `theorem cv353_13` (line 873), `theorem cv353_25` (line 874), `theorem cv353_29` (line 875), `theorem cv353_45` (line 876), `theorem cv353_49` (line 877), `theorem cv353_53` (line 878), `theorem cv353_61` (line 879), `theorem cv353_65` (line 880), `theorem cv353_73` (line 881), `theorem cv353_89` (line 882), `theorem cv353_113` (line 883), `theorem cv353_121` (line 884), `theorem cv353_125` (line 885), `theorem cv353_145` (line 886), `theorem cv353_149` (line 887), `theorem cv353_153` (line 888), `theorem cv353_181` (line 889), `theorem cv353_197` (line 890), `theorem cv353_221` (line 891), `theorem cv353_229` (line 892), `theorem cv353_245` (line 893), `theorem cv353_257` (line 894), `theorem cv353_265` (line 895), `theorem cv353_269` (line 896), `theorem cv353_277` (line 897), `theorem cv353_289` (line 898), `theorem cv353_293` (line 899), `theorem cv353_305` (line 900) (plus 373 more; see full source).

**Removed named declarations:** none.

**Approximate changed headers (first 15):** `theorem cn3530`.

## E457Bridge

Old Git blob: `37a70ba0536015809bcc23a82a51523721bb35d9`; late Git blob: `fcb2f626dedf215bb6450b8279551964b0c0e979`.

**New named declarations (first 35):** `def cand` (line 810), `def hcS` (line 813), `theorem filt_eq` (line 817), `theorem hcF_eq_hcS` (line 835), `theorem of_chunk` (line 841), `theorem cv457_1` (line 871), `theorem cv457_5` (line 872), `theorem cv457_9` (line 873), `theorem cv457_13` (line 874), `theorem cv457_17` (line 875), `theorem cv457_25` (line 876), `theorem cv457_29` (line 877), `theorem cv457_37` (line 878), `theorem cv457_41` (line 879), `theorem cv457_45` (line 880), `theorem cv457_49` (line 881), `theorem cv457_53` (line 882), `theorem cv457_61` (line 883), `theorem cv457_65` (line 884), `theorem cv457_73` (line 885), `theorem cv457_81` (line 886), `theorem cv457_85` (line 887), `theorem cv457_89` (line 888), `theorem cv457_97` (line 889), `theorem cv457_101` (line 890), `theorem cv457_109` (line 891), `theorem cv457_113` (line 892), `theorem cv457_117` (line 893), `theorem cv457_121` (line 894), `theorem cv457_125` (line 895), `theorem cv457_137` (line 896), `theorem cv457_145` (line 897), `theorem cv457_149` (line 898), `theorem cv457_153` (line 899), `theorem cv457_157` (line 900) (plus 550 more; see full source).

**Removed named declarations:** none.

**Approximate changed headers (first 15):** `theorem cn4570`.

## Required next gate

Run old/late sources against a clean pinned Lean+Mathlib environment, extract exact elaborated theorem types and transitive axiom prints, resolve imported bridge declarations, and compare both the dated source provenance and formal mathematical substance. Do not equate added declaration count with new theorems, proof acceptance, or novelty.
