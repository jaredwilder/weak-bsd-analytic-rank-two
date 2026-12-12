# Fifth pass — elliptic sequence source recovery and proof provenance

**Date:** December 12, 2026  
**Research estate:** [BSD main README](../README.md) · [Research atlas](RESEARCH_ATLAS.md) · [Fourth-pass receipt index](receipt-index/README.md)

## Recovered source that was absent after the fourth pass

The previously separate **December 12 source-preservation archive** was retrieved and inspected byte-for-byte, not inferred from the inventory. It contains **2,089 entries**. From it, the five elliptic divisibility / universal scalar-multiplication modules and their original compiler outputs were extracted into a standalone integrity-checked source release.

These are **2,295 Lean source lines**. The first four files build a complete adapted upstream mathematical stack from normalized elliptic divisibility sequences through multiplication polynomials; the fifth is supplementary examples. The earlier estate inventory counted **257 theorem/lemma declarations** across this package; that historical count is retained rather than replaced by a different parser's count.

| Exact original file | Lines | SHA-256 | Original receipt | Main subject |
|---|---:|---|---|---|
| `EDSPR.lean` | 1,347 | `7e86a1eb5023c5f6445d1acda5a77c1f47da3a146daf8936c7096b71e940715c` | `edspr.log`, `edspr.out` | Elliptic divisibility sequences, Ward relations, normalization |
| `ZS1.lean` | 322 | `0c178ec0d3390d818005b9f52e31ec5b3ff559b61f1008a0f1b76bce123b6987` | `zs1.log`, `zs1.out` | Mathlib EDS bridge, universal multiplication polynomials |
| `ZS2.lean` | 337 | `ac6c935db15883ea32fa588a0c3d5d64c7fd58896228fff0733513ab16db25a1` | `zs2.out` | Affine integer-multiplication coordinate formulas |
| `ZSP.lean` | 15 | `8ef29729251d6165fb201bdb8d4db03ec20923c27e96837172c94013c2116fdb` | `zsp.out` | Auxiliary polynomial-map examples |
| `ZSMUL.lean` | 274 | `f5c2b1f5171c8dbb826888aefd0fa9fe48f19ada6938f55488793832f9c1ed3c` | `zsmul.log`, `zsmul.out` | Jacobian and affine scalar multiplication |

### Two exact separately audited endpoints

The archived `zsmul.log` records standard Lean foundations for both:

```lean
PR41197.WeierstrassCurve.zsmul_eq_smulEval
PR41197.WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY
```

The first identifies scalar multiplication with the polynomial/Jacobian evaluation; the second gives the affine coordinate formula for integer multiples of the universal point. The original source includes the corresponding final `#print axioms` commands. Both archived axiom reports contain only `[propext, Classical.choice, Quot.sound]`.

For `EDSPR`, `ZS1`, `ZS2` and `ZSP`, the archived `*.out` wrappers report `VERDICT CLEAN`, `KERNEL_ERRORS 0` and `NAMED_HOLES 0`. These wrappers are compiler-job evidence, distinct from individual transitive axiom audits of every intermediate declaration.

### Authorship and mathematical provenance

The `EDSPR.lean` header credits **David Kurniadi Angdinata** and the **Apache-2.0** license, and its declarations live under `PR13782`. The `ZS1`, `ZS2` and `ZSMUL` files explicitly identify themselves as ports/adaptations of Mathlib **PR #41197**, itself a successor to **PR #13782**. The original names, comments and upstream attribution are preserved. Their integration into the strong-BSD descent is a valuable compatibility and proof-engineering asset; it is not represented as a new independent discovery of the classical EDS formulas.

## Integrity and replay path

The source-extraction helper [`scripts/extract_strongbsd_eds.py`](../scripts/extract_strongbsd_eds.py) checks the source ZIP identity, verifies each module's exact SHA-256, copies the modules and available receipts and writes its manifest. It refuses to overwrite an existing destination silently. The standalone release produced this pass is named **`BSD_FIFTH_PASS_DIVISION_POLYNOMIAL_SOURCE_PACKAGE.zip`** and carries the original source bytes, original compiled outputs, a SHA-256 list and a README. Its checked ZIP hash is:

```text
c813feb41dffb7e3a09bb68c2cacbe0827b493d2ed5e58d757b1ef78eb258bd0
```

The larger archived source ZIP it was extracted from has SHA-256:

```text
026323be80d604d996935d038ac9b2a3fcc7836ee48bc8ffc73eef87cea8603d
```

The extractor requires the historical ZIP, not the standalone release. Example reproducibility command (from a clone with the historical ZIP available):

```sh
python3 scripts/extract_strongbsd_eds.py BSD-2026-12-12-repository-import.zip
```

### Scope of the fifth-pass import

The **source package is delivered as a separate attachment** and the **source manifests and extraction script are committed to GitHub**. A complete raw copy of the five files is **not yet tracked in the GitHub tree**; preserving that distinction prevents a metadata commit from being mistaken for a source import. The original ZIP remains the authoritative source until its extracted files are incorporated. The present environment has no working Lean binary or connected compute-box/desktop transfer channel, so this pass verifies original bytes and archived receipts rather than claiming a fresh transitive rebuild.

## Where the recovered mathematics fits

The EDS / universal multiplication bridge underlies the later all-prime descent development. It is separate from the already-preserved [strong-BSD Tower](../solve/strongbsd/tower/Tower.lean), [Sha modules](../solve/strongbsd/sha), [unrestricted 608-shot proof vault](../solve/strongbsd/fullbsd-20261212) and the [21 curve-specific weak-BSD closures](CURVE_RECEIPTS.md). Together, these are independent assets in the same research program.

For the other 549 explicitly linked declaration receipts, see [direct-release index](receipt-index/DIRECT_RELEASES.md). For the historical **11,432** name-count reconstruction across the wider mathematics estate, see [theorem receipts](receipt-index/README.md).

The archive's exact mathematical scope is preserved: strong BSD remains the universal target, while the completed EDS and scalar-multiplication modules are separately catalogued and preserved.
