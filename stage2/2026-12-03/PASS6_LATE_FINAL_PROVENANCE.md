# Pass 6: source-linked late-final and bridge historical replay ledger

**Captured 2026-12-03 UTC (continuing PR #5).** The original Claude server sources were read directly, byte-identical Git blobs preserved without modifying originals. This is a *historical-replay audit*, NOT a new clean transitive Lean build, external priority result, or universal weak BSD theorem.

## New substantive source finding

The original server has end-to-end files `E257Final.lean` and `E313Final.lean`, each with a literal terminal theorem:

- `E257_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD R2n257.E`, compiled historical log `LEAN_RESULT E257Final rc=0 39s CLEAN`, recorded axioms `[propext, Classical.choice, Quot.sound]`.
- `E313_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD R2n313.E`, compiled historical log `LEAN_RESULT E313Final rc=0 43s CLEAN`, recorded axioms `[propext, Classical.choice, Quot.sound]`.

Both terminal proof bodies use a rank-two certificate transfer named `weakBSD_rank_two_of_f32_certificate`, the respective `R2n*.rank_eq_two` lemma, character sum cancellation, and corresponding `E*FareyLink.chi*_boundary_sum_vanishes`. They import `E*Bridge`, `E*Close`, `EFareyLink_*`, `Link41B`, and `FormalConjectures.Millennium.BSD`. This is direct endpoint-source evidence and **newly recorded historical acceptance evidence** beyond the originally emphasized E41/E137 pair. It does not establish publication priority; it is not an independent clean rebuild.

`E137Final.lean` was preserved again as a later original version; its historical final log reports `rc=0` and standard axioms as well.

## Source and receipt preservation

| Curve n | Later bridge log | Original final log | Terminal proof source | Interpretation |
|---|---|---|---|---|
| 137 | rc 0; 11 named standard-axiom prints | rc 0; standard axioms | [E137Final.lean](late-finals/E137Final.lean) | historical compilation success |
| 257 | rc 0; 11 named standard-axiom prints | rc 0; standard axioms | [E257Final.lean](late-finals/E257Final.lean) | historical compilation success |
| 313 | rc 0; 11 named standard-axiom prints | rc 0; standard axioms | [E313Final.lean](late-finals/E313Final.lean) | historical compilation success |
| 353 | no terminal `LEAN_RESULT` in inspected log; live process observed | no final log found | [E353Final.lean](late-finals/E353Final.lean) | **source only; replay in progress, not accepted** |
| 457 | earlier log records rc 143; new source-matched compile process observed | no final log found | [E457Final.lean](late-finals/E457Final.lean) | **source only; do not treat as success** |

A separate E761 bridge compile was also active on the shared server at inspection; it is outside this five-version register. **Do not stop or duplicate other agents' live compilers.** The E353/E457 processes may yield new receipts in a future source read; this ledger deliberately freezes only what was actually observed at the inspection.

The six **completed** bridge/final logs for E137/E257/E313 have been copied with exact Git object identities under [late-receipts/](late-receipts/). The five final Lean sources are copied byte-for-byte under [late-finals/](late-finals/). Each copied Git blob matches `git hash-object` for the live original at observation. The bridge source SHA-256s, Git blob IDs, build outcome classes, and the explicit unresolved fresh-replay gate are in [Q03_LATE_FINAL_REPLAY_LEDGER.tsv](Q03_LATE_FINAL_REPLAY_LEDGER.tsv).

**Build environment in the server's original project:** Lean `v4.33.1`; FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; mathlib4 commit `0df444a360eaa60ab8c11dca51a86af692955474`. Reproducibility still requires pinning each module's transitive `.olean` source, inspecting imported axioms, and clean rebuilding. Original `bf.sh` compiles from the source copied to `bridgefam/olean/`.

## Scope and trust boundaries

- `rc=0` with `#print axioms` is significant **historical** proof acceptance; not a new independent result this pass.
- E353/E457 `.lean` files already exist, but **written theorem text is not kernel acceptance**; E457 `rc=143` indicates a terminated prior attempt, not necessarily a mathematical error.
- Previous reports mentioned 17 claimed curve results; **do not simply change that total** until each unique curve/end theorem is deduplicated and freshly source-pinned. The evidence now specifically calls for additional E257/E313 review.
- Added declarations in bridge versions are not all distinct discoveries. The sibling [source-comparison report](Q03_BRIDGE_VERSION_SOURCE_REPORT.md) lists names and heuristic header changes only.
- Q02 and Q03 remain **OPEN** until clean end-to-end replay, transitive dependency mapping, and dated prior-art comparison; no unconditional universal Rat.weakBSD theorem has been established.
