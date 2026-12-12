# Research atlas

**Jared Wilder · BSD mathematical estate · December 12, 2026**

[Research front page](../README.md) · [Historical record](HISTORICAL_README_2026-12-11.md) · [Master estate ledger](../stage2/2026-12-03/MASTER_ESTATE_SYNTHESIS.md)

This index brings together the mathematical packages preserved in the stacked research branches and the December 12 vault. The source and receipt directories were copied as original Git tree objects onto main; their contents are unchanged. Counts are the release manifests' local modules and audited endpoint labels, not an additive unique theorem count. The release-specific README and theorem declarations supply exact hypotheses and scope.

[Selected theorem signatures and direct receipts](SELECTED_THEOREMS.md) · [Fourth-pass audit](FOURTH_PASS_2026-12-12.md)

## Curve-specific BSD proofs

The estate records **21 unconditional weak-BSD curve proofs**, six of analytic rank two. E34 is the sixth rank-two result, recovered from the research stack and now preserved on main. Its two direct final compiler outputs list only the standard Lean foundations for both native and original-curve targets.

- [Six rank-two proofs and original logs](../README.md#rank-two)
- [E34 source](../evidence/bsd-e34-full-close-20261203/E34FullClose.lean) · [Shared replay](../evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) · [Exact certificate](../evidence/bsd-e34-full-close-20261203/certificate.json)
- [Fresh E137/E257/E313 source replays](../stage2/2026-12-03/PASS6_FRESH_KERNEL_REPLAYS.md)

## Foundational research releases (December 1–2)

[Eight source-pinned releases and 184 exact declaration names](FOUNDATIONAL_RELEASES.md) cover 86 production modules, including five native height releases (31 modules, 82 endpoints), genuine CM−71 ideal-class arithmetic, Galois/Frobenius, and native E34 continuation. The same register includes the separate 45-endpoint symmetric-square/Rankin–Selberg coefficient engine and Tate-prime half-residue development.

[112 archived campaign directories and original handoffs](CAMPAIGN_DIRECTORY.md) · [All 21 curve receipt records](CURVE_RECEIPTS.md).

## The fourteen research packages

[Direct declaration and receipt register](receipt-index/DIRECT_RELEASES.md) — 459 distinct release-scoped names reconstructed from the individual module compiler logs, with all source and log locators checked. The same index covers 90 names from the strong-BSD tower and Sha modules.

### Unconditional E34 weak BSD

Exact rank two; lower bound 6821/100 on normalized second half-Mellin moment; 300 verified coefficients, 22 nodes and 21 panels.

**Release:** 80 modules; 115 audited labels. **Key endpoints / modules:** `E34Cert.actual_E34_weakBSD; E34Cert.original_E34_weakBSD; E34Cert.certified_second_moment`.

[Original package](../evidence/bsd-e34-full-close-20261203) · [Release explanation](../evidence/bsd-e34-full-close-20261203/README.md) · [Research PR #8](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/8)

### E34 central strike

Exact central zero, native Fricke law, completed functional equation, first derivative zero and rank-to-order lower bound.

**Release:** 5 modules; 17 endpoints. **Key endpoints / modules:** `Central strike`.

[Original package](../evidence/bsd-e34-central-strike-20261203) · [Release explanation](../evidence/bsd-e34-central-strike-20261203/README.md) · [Research PR #7](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/7)

### Universal native cusp route

Subquadratic native growth; all-cusp decay and entire continuation given true slash law; finite-generator criterion.

**Release:** 4 modules; 13 endpoints. **Key endpoints / modules:** `NativeGrowth; NativeCusp; NativeAnalytic; NativeGenerators`.

[Original package](../evidence/bsd-native-cusp-strike-20261204) · [Release explanation](../evidence/bsd-native-cusp-strike-20261204/README.md) · [Research PR #10](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/10)

### Absolute Frobenius

Existence of arithmetic Frobenius for arbitrary Galois extensions, prescribed lifts, actual E2605 local Kummer nonspan.

**Release:** 10 modules; 23 endpoints. **Key endpoints / modules:** `AbsoluteCompact; AbsolutePrescribed; E2605InertLocal`.

[Original package](../evidence/bsd-absolute-frobenius-local-20261204) · [Release explanation](../evidence/bsd-absolute-frobenius-local-20261204/README.md) · [Research PR #12](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/12)

### Auxiliary prime theorem

Arbitrarily large primes p≡11 mod 12, inert in Q(√−71), with exact torsion action, full-vector Kummer separation and inertia conditions for independent rational classes.

**Release:** 10 modules; 23 endpoints. **Key endpoints / modules:** `BSDCyclo.E2605_any_independent_pair_aux_prime`.

[Original package](../evidence/bsd-auxiliary-prime-full-vector-20261204) · [Release explanation](../evidence/bsd-auxiliary-prime-full-vector-20261204/README.md) · [Research PR #13](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/13)

### Native inert Euler factors

For primes p≡11 mod 372, genuine point count (p+1)² and native polynomial (1+pX)².

**Release:** 7 replayed modules; 17 audits. **Key endpoints / modules:** `Native inert factor`.

[Original package](../evidence/bsd-cm31-native-euler-20261204) · [Release explanation](../evidence/bsd-cm31-native-euler-20261204/README.md) · [Research PR #14](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/14)

### All good unramified fibres

Quadratic Jacobi-sum lifting and exhaustive native local split/inert polynomial products outside {2,3,5,31,521}.

**Release:** 14 modules; 36 endpoints. **Key endpoints / modules:** `BSDLift.all_good_native`.

[Original package](../evidence/bsd-cm31-all-good-primes-20261204) · [Release explanation](../evidence/bsd-cm31-all-good-primes-20261204/README.md) · [Research PR #15](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/15)

### Global native base change

Five exceptional primes; global arithmetic-function convolution; analytic L-series product over Q(√−31), genuine continuation and exact E2605 rank gate.

**Release:** 21 modules; 61 endpoints. **Key endpoints / modules:** `BSDExcept.every_prime_native; BSDExcept.native_global_LFunction; BSDExcept.true_native_product_gate`.

[Original package](../evidence/bsd-cm31-global-product-20261204) · [Release explanation](../evidence/bsd-cm31-global-product-20261204/README.md) · [Research PR #16](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/16)

### Native modular parametrization

Native weight-two cusp form, exact coefficients, nonconstant normalized complex point map and Hecke-7 trace.

**Release:** 10 modules; 26 endpoints. **Key endpoints / modules:** `BSDTwist.normalized_nonconstant_map`.

[Original package](../evidence/bsd-e2605-modular-param-20261204) · [Release explanation](../evidence/bsd-e2605-modular-param-20261204/README.md) · [Research PR #17](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/17)

### Real CM trace and cusp charts

Real normalization, exact Fricke/conjugation exchange, unique real trace lift and analytic/meromorphic charts at every rational cusp.

**Release:** 9 modules; 30 endpoints. **Key endpoints / modules:** `BSDReal.normalized_real_cusp_map`.

[Original package](../evidence/bsd-e2605-real-cusp-descent-20261204) · [Release explanation](../evidence/bsd-e2605-real-cusp-descent-20261204/README.md) · [Research PR #18](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/18)

### Algebraic CM source lattices

Degree-two modular polynomial, norm-eight self-isogeny and algebraic nonsingular rescaled coefficients of all three literal CM source lattices.

**Release:** 8 modules; 26 endpoints. **Key endpoints / modules:** `Actual CM lattice algebraic models`.

[Original package](../evidence/bsd-cm31-algebraic-models-20261204) · [Release explanation](../evidence/bsd-cm31-algebraic-models-20261204/README.md) · [Research PR #19](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/19)

### Integral j-invariants

Monic degree-13 annihilator by exact cubic norms and degree-40 factorization, giving integral j-invariants for all three actual CM sources.

**Release:** 3 modules; 10 endpoints. **Key endpoints / modules:** `Integral CM31 invariants`.

[Original package](../evidence/bsd-cm31-integral-j-20261205) · [Release explanation](../evidence/bsd-cm31-integral-j-20261205/README.md) · [Research PR #20](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/20)

### Exact CM31 cubic and sextic field

Irreducible minimal polynomial X³+39491307X²−58682638134X+1566028350940383; three distinct roots; Q(j₀,√−31) of degree 6.

**Release:** 9 modules; 29 endpoints. **Key endpoints / modules:** `ExactField; DegreeSix`.

[Original package](../evidence/bsd-cm31-exact-class-field-20261205) · [Release explanation](../evidence/bsd-cm31-exact-class-field-20261205/README.md) · [Research PR #21](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/21)

### Eta-coordinate arithmetic descent

Global exact eta coordinates, two-torsion ambiguity and algebraic elliptic primitive lift for algebraic j; all three unshifted CM inputs.

**Release:** 13 modules; 33 endpoints. **Key endpoints / modules:** `BSDArith.algebraic_primitive; BSDArith.actual_CM_primitive`.

[Original package](../evidence/bsd-e2605-eta-arithmetic-map-20261205) · [Release explanation](../evidence/bsd-e2605-eta-arithmetic-map-20261205/README.md) · [Research PR #22](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/22)

## Universal weak-BSD development

- [Proof-route compiler](../stage2/2026-12-03/bsd-route-compiler) (PR #6): exact rank obligations and independent-point threshold equivalence, corrected modularity route.
- [Frozen universal proof source](../solve/gapiso/whole/FullProofS115.lean) and [kernel output](../solve/gapiso/whole/FullProofS115.log).
- [Universal reduction and modularity specification correction](../solve/gapiso/whole/FullProofS105.lean).
- [Master ledger and original three fresh final-source replays](../stage2/2026-12-03).

## Strong BSD and continuous cohomology

[Strong-BSD tower](../solve/strongbsd/tower/Tower.lean) · [Tower log](../solve/strongbsd/tower/Tower.log) · [Latest universal source and 608 shots](../solve/strongbsd/fullbsd-20261212)

| Module | Source | Compiler output |
|---|---|---|
| ShaH1 | [Lean](../solve/strongbsd/sha/ShaH1.lean) | [Receipt](../solve/strongbsd/sha/ShaH1.log) |
| ShaH1Class | [Lean](../solve/strongbsd/sha/ShaH1Class.lean) | [Receipt](../solve/strongbsd/sha/ShaH1Class.log) |
| ShaJoin | [Lean](../solve/strongbsd/sha/ShaJoin.lean) | [Receipt](../solve/strongbsd/sha/ShaJoin.log) |
| ShaKummer2 | [Lean](../solve/strongbsd/sha/ShaKummer2.lean) | [Receipt](../solve/strongbsd/sha/ShaKummer2.log) |
| ShaOrbit | [Lean](../solve/strongbsd/sha/ShaOrbit.lean) | [Receipt](../solve/strongbsd/sha/ShaOrbit.log) |

The five modules cover explicit continuous degree-one cohomology, classes modulo coboundaries, torsion lifting, Kummer theory and Galois orbits. The full strong-BSD vault now contains the 2,386-line TB15_285R1 source, its original compiler diagnostics, all 608 proof shots and logs, and build tools.

## Archive provenance

| Source branch snapshot | Git object imported | Main destination |
|---|---|---|
| [Research stack, PR #22](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/tree/29def08eb4bac54a90ab6549e64ef9bd9dd99c53) | `75ed02e7e1e8d691fb56b41bc79a79545bd546f2` | `evidence/` |
| Same snapshot | `e59ab99388a70437b049ee6f777a5fa4c54754de` | `stage2/2026-12-03/` |
| [Sha vault, PR #25](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/tree/d420532d1e6d4f9da4a46a1956edddfc209f9467) | `10b789fd55aba3627fd6f4d13bfa0d5bd3a5e0e1` | `solve/strongbsd/sha/` |
| [Full BSD vault, PR #26](https://github.com/jaredwilder/weak-bsd-analytic-rank-two/tree/ed9e72eefdc85c0dec1de30fb2fa9065b8246473) | `f6d0c3d297d42a30454aacb912346b98303ab814` | `solve/strongbsd/fullbsd-20261212/` |

The previous README, earlier vault manifests and original research branches are preserved. No new proof claim is inferred from a file count. Existing release replays use their pinned compiled dependencies; a clean transitive rebuild is a separate verification step.
