# Strong BSD over Q, whole proof: state on 2026-12-12

Frozen theorem (sha bba90fc249f71e7c), statement unchanged:

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E
```

Best whole-proof file: `TB15_285R1_fullBSD_Q.lean` (2,386 lines, no sorry, no admit, no axiom).
The kernel reports 5 errors. Its log is `TB15_285R1_fullBSD_Q.fire.log`:

| line:col | kernel error | what it needs |
|---|---|---|
| 1701:111 | Tactic `assumption` failed | name the ¬IsIntegral hypothesis explicitly |
| 1702:57 | Tactic `assumption` failed | same |
| 2275:8 | unsolved goals `¬(toProjective E).tamagawaProduct = 0` | each local c_p ≥ 1, so the product is nonzero |
| 2301:8 | unsolved goals (order = rank) | `(·-1)^(-r) * L` against `(·-1)^(-(n).untop₀) • L`, then n = r |
| 2384:81 | Application type mismatch | the limit of hlim is not yet identified with the trailing coefficient of L at 1 |

The last two carry the real BSD content: order = rank, and the leading-coefficient identity.

Contents:
- `all-shots.tar.gz` holds all 608 whole-proof shots (TB series) and their kernel logs.
- `tools/` holds the fire and build scripts (`fire_full.py` fires K files in parallel at the Lean box).
- `brief-20261212-fullbsd-take-it.md` is the outside-model brief. Gemini (gemini-4-carbon) returned empty
  answers at 8k and 32k max tokens because hidden reasoning used the whole budget. There is no answer to report.

## Open inputs that the five-error list does not show (added 2026-12-21)

Lean can drop a named hole inside a nested `have` or `obtain` from its error list, so these are listed by hand:

| line | open input | what it is |
|---|---|---|
| 269 | `?sha_uniform_exponent` | one N > 0 that kills every class of Sha, for an arbitrary curve over ℚ |
| 1899 | `?local_decomposition_root` | the root condition at the decomposition group, used in the finiteness of Sha[p] |
| 260 | `HasseWeil.exists_hasMeromorphicContinuation` | imported from FormalConjectures, where its proof is a `sorry` |
