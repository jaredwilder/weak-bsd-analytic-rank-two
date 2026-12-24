# Replaying the strong-BSD proofs

Every strong-BSD file in this repository is checked against one Lean workspace: OpenAI's
[openai/math](https://github.com/openai/math) `lean/` project, which supplies Mathlib and the `OAI` library the proofs
import. These are the exact pins the kernel logs were produced with (read from the checking machine on 2026-12-23):

| Component | Pin |
|---|---|
| openai/math | `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| Lean | `leanprover/lean4:v4.34.1` (from `lean/lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (from `lean/lake-manifest.json`) |
| TauCeti | `3bed7e37f3c504a99e8c07e9f309540812a7aa90` (required by openai/math's `lakefile.lean`) |

## Steps

```sh
# 1. the workspace at the pinned commit
git clone https://github.com/openai/math.git
cd math && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2
cd lean

# 2. the toolchain and prebuilt Mathlib (elan reads lean-toolchain)
lake exe cache get
lake build

# 3. check a proof file from this repository against it
lake env lean /path/to/weak-bsd-analytic-rank-two/solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean
```

A proof file is a single standalone `.lean` file that imports `Mathlib`, `TauCeti` and the `OAI` modules, all of which
the workspace provides, so step 3 needs no build of this repository.

## What you should see

For `S5_IFF6a_fullBSD_Q.lean`, compare your output with the
[recorded log](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.log):

- `FullBSDQ.fullBSD_iff_formula`, `FullBSDQ.fullBSD_iff_core` and `FullBSDQ.fullBSD_iff_core_bad` each print
  `depends on axioms: [propext, Classical.choice, Quot.sound]`;
- the only `error` is `unsolved goals` at line 6811, inside the frozen theorem `fullBSD_Q`, whose proof the file
  leaves open; the three equivalences do not depend on it.

For the one-error whole proof `OM5_fullBSD_Q.lean`, the recorded log is
[OM5_fullBSD_Q.log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log): one error, the BSD
formula with its six named cases.

## Hashes

Each proof folder carries a `SHA256SUMS` (or `MANIFEST.sha256`) for its `.lean` and `.log` files, so a reader can
confirm they are checking the same bytes the logs describe.
