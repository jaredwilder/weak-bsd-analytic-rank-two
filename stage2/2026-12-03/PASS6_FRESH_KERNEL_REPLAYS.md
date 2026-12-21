# Pass 6: fresh Lean kernel replays of three rank-two curve-specific weak-BSD endpoints

**Scope:** source-level re-elaboration of terminal theorems against the *existing* imported `.olean` packages on the original GPT-BOX; NOT a clean transitive dependency rebuild; NOT a proof of universal rational weak BSD; NOT a priority determination.

## Direct observations (December 3, 2026 UTC)

| Parameter | Actual final theorem | New Lean exit | New `#print axioms` | Approx. run |
|---|---|---:|---|---:|
| 137 | `E137_weakBSD_final : WeakBSD R2n137.E` | 0 | `[propext, Classical.choice, Quot.sound]` | 31.2s |
| 257 | `E257_weakBSD_final : WeakBSD R2n257.E` | 0 | `[propext, Classical.choice, Quot.sound]` | 39.9s |
| 313 | `E313_weakBSD_final : WeakBSD R2n313.E` | 0 | `[propext, Classical.choice, Quot.sound]` | 48.5s |

These statements are written using the actual `WeierstrassCurve.Affine.NumberField.WeakBSD` predicate (not a surrogate with the same name). Each printed axiom set is produced by a **new Lean invocation** over the frozen terminal source; the full raw transcript is archived below. The sources and fresh logs have Git-object byte identity checks against the server originals. The original source SHA-256 for each row and its corresponding frozen Git blob are in [Q02_FRESH_ENDPOINTS.tsv](Q02_FRESH_ENDPOINTS.tsv).

## Reproducible artifacts now in the PR

- Fresh compiler stdout: [E137](fresh-replays/fresh_E137_final.log), [E257](fresh-replays/fresh_E257_final.log), [E313](fresh-replays/fresh_E313_final.log).
- Fresh per-invocation source hash and environment manifests: [E137](fresh-replays/fresh_E137_replay_manifest.json), [E257](fresh-replays/fresh_E257_replay_manifest.json), [E313](fresh-replays/fresh_E313_replay_manifest.json).
- Exact resolved import search paths: [frozen environment list](fresh-replays/fresh_E257_paths.json).
- Immutable full source text: [E137](late-finals/E137Final.lean), [E257](late-finals/E257Final.lean), [E313](late-finals/E313Final.lean).
- Replay harness: [replay_final_with_dependencies.py](replay_final_with_dependencies.py), which reads the originals and compiles without writing imported `.olean` objects. It fails closed for ambiguous missing module paths.

### Import-path recovery itself revealed a cross-program connection

The initial clean invocation could not locate `ClaudeE34FareyChecks`; subsequent module loading also required `E257Close`, `AllEllipticHeightParallelogram`, `TrueEllipticApproxParallelogram`, `TriplingGroup`, `TrueEllipticHeightNorthcott`, and `ActualNeronTateQuadraticScaling`. The harness resolved the remaining unique `.olean` directories, saved the concrete search path and then obtained successful final theorem checks.

**Interpretation:** those module artifacts participate in the transitive *import closure* of this compilation. This is not yet a theorem-level usage edge: an imported module may be unused in a particular terminal proof. Resolve actual declaration dependencies before treating the connection as a mathematical theorem dependency.

## Reproducibility pin

- FormalConjectures project commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`
- Lean version: `v4.33.1`
- Import artifacts: live previously compiled `.olean` files from the original server workspaces, paths preserved in the manifest, not all independently rebuilt from SHA-pinned sources.

## Open mathematical and scientific gates

1. **Transitive clean kernel replay:** build each imported project package from source in an isolated pinned checkout; link exact `.olean` to source SHA, inspect `#print axioms`, prove that no hidden context changes the terminal theorem.
2. **Full curve table:** reconcile these additional terminals against the originally reported 17 named curves, comparing exact equations, rank, isogeny, theorem declarations and duplicate source versions. Do not increment a headline count by assumption.
3. **Other late variants:** E353/E457 are source-preserved but not accepted by a *completed* new final replay in this pass. Separate E353, E457 and E761 compilation processes were running on the shared machine; do not interrupt.
4. **Novelty:** compare this certificate+L-function+descent method with dated competing developments. A public December 1, 2026 rank-two E41 package by MoistGavin independently combines central-value certificates, rank bounds, and Fourier arguments (https://gist.github.com/MoistGavin/72649f5513f3e64f2f6b20aff07e73c3); a different package describes rank-two 137,145,194 (https://gist.github.com/MoistGavin/8f53c439aaee153925239ed8ea790925). The limited sources consulted did not establish exact E257/E313 source overlap, but **absence in this sample is not a worldwide-first finding**. Direct theorem+method+date comparisons remain mandatory.
5. **Algorithmic theory:** the uniform Farey obstruction / Tunnell identity and the nine-dimensional Smith quotient remain separate unresolved general-mathematical novelty work.

**Result:** three newly replayed curve-specific theorem endpoints, three complete compiler transcripts, three checked source manifests, and an import-recovery harness are now persistent and shareable. Stronger than historical assertions; narrower than exhaustive transitive verification.
