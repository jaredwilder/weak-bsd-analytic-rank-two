# Weak BSD, kernel-checked: 20 elliptic curves at ranks 0, 1 and 2

**Jared Wilder, 2026-11-28 to 2026-12-02.** Built in Claude Code sessions (Anthropic; the rank-2 closes by Claude Opus 5.5 in
session 3a7a56a6) on a Lean 4 / Mathlib / FormalConjectures stack, with pieces from a peer GPT-6 workspace (the GPT
workspace sources are frozen here too, in `box-src/`).

This vault holds the estate's whole weak BSD record: every proof file, every compile log, every round of the race, the
repo and the solve campaigns, the certificate engine and its sweeps, and the peer box sources.

## The size of the whole record

**11,432 distinct theorems kernel-checked with only Lean's three standard axioms.** Each one printed
`depends on axioms: [propext, Classical.choice, Quot.sound]` in a compile log with no `sorry` and no error. 135 of them
are weak BSD statements: closes, classes, equivalences and reductions.

- **Where the theorems were checked:**
  - 10,952 in the GPT-6 lanes;
  - 242 in the Claude lanes on the box;
  - 308 in the estate's local logs (52 overlap the box logs).
- **The corpus:** 914 campaigns, 39,846 source files and 11,862 Lean files. Two independent scans found zero drift
  between them.
- **Receipts:**
  - the counter: `solve/count_clean_theorems.py`, with its output in `count_clean_theorems.log`;
  - the inventory: GPT-6's Stage 1, under `stage1/2026-12-02/` (`index/PASS1_SUMMARY.json`,
    `index/HISTORICAL_AXIOM_PRINTS.tsv.gz`).

Many of these theorems carry hypotheses. The count is of kernel-checked statements. The unconditional curve closes are
counted separately below.

## What is proved

The statement is FormalConjectures' own `WeakBSD`: the L-function continues meromorphically, and its order at s = 1
equals the rank of the group of rational points. Every close below has **no hypotheses** and uses only Lean's three
standard axioms, `[propext, Classical.choice, Quot.sound]`.

### Twenty curves with unconditional weak BSD

| rank | curve(s) | theorem | receipt (sha256 prefix) |
|---|---|---|---|
| **2** | y² = x³ − 1681x (n = 41) | `E41_weakBSD_final` | `solve/gapiso/E41Final6.lean` (2b947484d515517c) |
| **2** | y² = x³ − 18769x (n = 137) | `E137_weakBSD_final` | `solve/gapiso/e137final/E137Final_c.lean` (516271220740d394) |
| **2** | y² = x³ − 66049x (n = 257) | `E257_weakBSD_final` | `solve/gapiso/rank2final/E257Final.lean` + `.log` (52f107b448f281b8) |
| **2** | y² = x³ − 97969x (n = 313) | `E313_weakBSD_final` | `solve/gapiso/rank2final/E313Final.lean` + `.log` (e333b5bb9ee9f444) |
| **2** | y² = x³ − 124609x (n = 353) | `E353_weakBSD_final` | `solve/gapiso/rank2final/E353Final.lean` + `.log` (8655f169a1c0e32e) |
| 1 | y² = x³ − 25x (n = 5) | `E5_weakBSD` | `race/E5_weakBSD_CLEAN.lean` + `.out` (a8ba7c2f1e1f74f9) |
| 1 | y² = x³ − 169x (n = 13) | `E13_weakBSD` | `solve/e13close/e13close.lean` (5e859a3b23093a2a) |
| 1 | y² = x³ − 841x, y² = x³ − 1369x (n = 29, 37) | `E29_weakBSD`, `E37_weakBSD` | `solve/close2937/close2937.lean` (346e5c4231398400) |
| 1 | y² = x³ − 2809x, y² = x³ − 3721x (n = 53, 61) | `E53_weakBSD`, `E61_weakBSD` | `solve/close5361/close5361.lean` (99cda7a4640cc61e) |
| 0 | y² = x³ − x (32a2) | `E32_weakBSD` | `solve/s7t4_E32_weakBSD_CLEAN.lean` (7c596cc1dce3e47f) |
| 0 | y² = x³ + 4x (32a1) | `W32_weakBSD` | `race/W32a1_weakBSD_CLEAN.lean` + `.out` (10fd21486bf60ba3) |
| 0 | y² = x³ − 11x − 14 (32a3) | `W33_weakBSD` | `race/W32a3_weakBSD_CLEAN.lean` + `.out` (9862e5606829ec74) |
| 0 | 32a4 | `W34_weakBSD` | `race/W32a4_weakBSD_CLEAN.lean` + `.out` (a4dffb6347719aa6) |
| 0 | the whole 36a class: y² = x³ + 1, x³ − 27, x³ − 15x + 22, x³ − 135x − 594 | `class36_weakBSD` | `solve/class36_weakBSD_CLEAN.lean` (0ad36a56b632e124) |
| 0 | y² = x³ − 27 on its own (3-isogenous to 36a1) | `C27_weakBSD` | `solve/c27_weakBSD_CLEAN.lean` (9b7f1784e58804da) |
| 0 | y² = x³ − 9x (n = 3) | `E9_weakBSD_v4` | `solve/e9g/e9g_full.lean` (75397fbd273ff67d) |

That is two full isogeny classes (32a and 36a, four curves each), the congruent-number curves for n = 3 and every prime
n ≡ 5 mod 8 below 65, and five curves of analytic rank 2.

- **Rank 2 (E41, E137, E257, E313, E353).** E41 and E137 were, to our search on 2026-12-02, the first complete
  proof-assistant proofs of weak BSD at analytic rank 2. E257, E313 and E353 closed on 2026-12-02 and 2026-12-03 with
  the same chain; each final log prints `depends on axioms: [propext, Classical.choice, Quot.sound]` and
  `LEAN_RESULT ... CLEAN` (39 s, 43 s, 48 s). GPT-6's Stage 2 pass 6 (PR #5) re-ran E137, E257 and E313 from their
  final sources against the compiled imports and all three exited 0 with the same three axioms.
- **Rank 2, next.** E457 and E761 have their Farey certificates and final files written. Their bridge builds have not
  finished: E457 was killed after 24,962 s and E761 timed out at 40,000 s.
- **Rank 2, E34 (y² = x³ − 1156x).** GPT-6's PR #8 reports an unconditional native close: algebraic and analytic rank
  both exactly 2, by an exact lower bound on the second Mellin moment. It is not yet replayed on this kernel.
- **Rank 1 (E5 family)**: every prime n ≡ 5 mod 8 below 65 is closed. A peer proof shows this family is infinite and
  pairwise non-isogenous.
- **Rank 0**: the 32a and 36a classes are each closed in full. Every curve in them is proved.

### General theorems, for every elliptic curve over ℚ

- `weakBSD_rank_of_descent` covers every rank r. Its inputs:
  - the analytic order at s = 1 is r;
  - the rank is at least r;
  - the curve has full rational 2-torsion;
  - #E/2E ≤ 4·2^r.

  It concludes WeakBSD, with the rank derived inside the proof.
- `weakBSD_rank_two_of_bridge_descent` covers rank 2. Its inputs:
  - a symmetric completed L-function Λ = G·L with G(1) ≠ 0;
  - L(1) = 0 and Λ''(1) ≠ 0;
  - full 2-torsion and #E/2E ≤ 16;
  - rank at least 2.

  It concludes WeakBSD.
- **Class transfer.** These theorems close any curve sharing a closed curve's L-function and rank. They also close
  every curve whose local minimal models match E32's.
  - `weakBSD_of_isogenous_to_C36` and `weakBSD_of_C36_class` for 36a;
  - `weakBSD_E32_class` and `weakBSD_E32_of_minimal` for E32;
  - `weakBSD_transfer`.
- **Templates**: `weakBSD_rank_zero_template`, `weakBSD_rank_one_template`, `weakBSD_order_template` and
  `weakBSD_of_rank_zero`. The last one says: any curve of rank 0 whose continuation is analytic and nonzero at 1
  satisfies WeakBSD.
- **Modular route.**
  - `weakBSD_of_cuspForm` and `weakBSD_of_cusp_coeff` take a curve from its cusp form to WeakBSD.
  - The eta-quotient laws `etaProd_fricke`, `etaProd_selfdual` and `etaProd_periodic` hold at any level
    (`race/js15*`, `race/js17*`).
- **Mordell–Weil over ℚ.** `mordell_weil_Q` is checked with the standard axioms only.

### The frozen problem statement

`Rat_weakBSD_frozen12` (`solve/gapiso/E41Frozen12.lean`) is FormalConjectures' `Rat.weakBSD`, verbatim. It compiles
with exactly one `sorry`: for curves not otherwise covered, it is still open whether the analytic order of an
analytic-at-1 continuation equals the rank. These regions are discharged inside it:

- the classes of E41, E5 and E9;
- E32, up to local minimal models;
- the every-rank descent region;
- the general rank-2 bridge region.

`Rat_weakBSD_frozen_E137` (`solve/gapiso/e137final/E137Frozen.lean`) does the same for E137's class.

### The universal statement, reduced on the kernel to two named inputs

`Rat_weakBSD_of_modularity1_rank` (`solve/gapiso/whole/FullProofS105.lean`, sha256 b0b8677e07e7c20d; log 8ed2fcc3c5e089f2)
holds for **every** elliptic curve over ℚ with only the three standard axioms:

```lean
theorem Rat_weakBSD_of_modularity1_rank (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (hmod : modularity1 E)
    (hord : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E
```

Everything between the two inputs and FormalConjectures' `WeakBSD` is proved inside it: the explicit Euler product of
the Hasse–Weil L-function, the local factor at every good prime (good reduction over the completion and the point-count
bridge), the factors at the bad primes, the Hecke multiplicativity of a normalised eigenform, and the identification of
the curve's L-function with the eigenform's, which gives the meromorphic continuation. What it takes as input:

- `modularity1 E`: E is modular, stated with **period-1** q-coefficients (Wiles; Breuil–Conrad–Diamond–Taylor).
- `hord`: the analytic order at s = 1 equals the rank.

The same file carries `Rat_weakBSD_whole`, the frozen statement itself, worked down to its open goals. Its c ≠ 0 branch
(Γ₀(N)-invariance of the q-series built from the curve's own coefficients) runs a Möbius split, a residue split, a
root-of-unity filter and a character collapse, all accepted by the kernel; on 2026-12-03 the kernel confirmed that
branch closes back onto F(g·τ) = (cτ+d)²·F(τ), which is the modularity input above.

### The frozen theorem itself, worked branch by branch on the kernel (12-03)

`Rat_weakBSD_whole` in `solve/gapiso/whole/FullProofS115.lean` (sha256 aa35dde35c8d7eeb; kernel log fef2880cf36903c3)
is the frozen universal statement, character for character, with its proof written out on every elliptic curve over
ℚ. It routes through the two-input reduction above, installs Mordell–Weil (`mordell_weil_Q`), and splits on the analytic
order of the continuation at s = 1. These parts are proved inside the frozen theorem and accepted by the kernel:

| analytic order at s = 1 | proved inside `Rat_weakBSD_whole` |
|---|---|
| 0 | **2-descent region:** full rational 2-torsion and #E/2E ≤ 4 give rank 0 = order. **Everywhere else:** L(E,1) ≠ 0, derived as the value at 1 of the continuation's meromorphic normal form (`toMeromorphicNFAt`), so it does not depend on the value any particular continuation takes at the point 1. |
| 1 | **Rank ≤ 1:** 2-descent region (#E/2E ≤ 8). Everywhere else, the normal form is analytic at 1 with L(E,1) = 0 and L′(E,1) ≠ 0 derived from its Taylor data. **Rank ≥ 1:** closes as soon as a point of infinite order is exhibited. |
| ≥ 2 | **Every-rank descent region:** analytic order r ≤ rank, full 2-torsion and #E/2E ≤ 4·2^r give rank = r = order. **Order-template region:** the Taylor data of L at 1 matching the rank gives order = rank. |

The kernel names every remaining goal, with these case labels (`FullProofS115.log`):

| kernel case | what it asks for |
|---|---|
| `N`, `f`, `hf`, `hap` (647:11) | modularity of E with period-1 coefficients |
| `kolyvagin0` (672:6) | a point of infinite order forces L(E,1) = 0 |
| `kolyvagin` (706:10) | L′(E,1) ≠ 0 rules out two independent points |
| `heegner`, `heegner_infinite` (734:10) | the Heegner point of infinite order at analytic order 1 |
| `neg` (764:10) | order = rank at analytic order ≥ 2 outside the descent and template regions |

The first five are exactly modularity (Wiles; Breuil–Conrad–Diamond–Taylor) and Gross–Zagier–Kolyvagin; every other step
from FormalConjectures' definitions down to those goals is kernel-checked. The chain of whole-proof shots that built this
is `FullProofS106`–`FullProofS115`, each with its kernel log beside it; per-run logs are in `whole/runlogs/`.

**Integrity check built along the way.** Inside this file, a hole written as `exact absurd h ?name` produced no kernel
error, while the same line on its own is rejected (`HoleProbe.lean`: `don't know how to synthesize placeholder`,
`depends on axioms: [sorryAx]`). Every hole in `FullProofS115` is written with `refine`, so the kernel reports each one
by name, and the two holes it exposed as false as stated (L analytic at 1 for an arbitrary continuation) were removed by
passing to the normal form.

### FormalConjectures' Modularity Theorem statement is false as written

At formal-conjectures commit 9097e2f9, `ModularityConjecture.modularity_conjecture` (category *research solved*) states
`modularityConjecture E`, which reads the eigenform's coefficients `a_[n]` off the q-expansion at period N. The estate
proves, with the three standard axioms, that this statement is false for every curve:

- `fc_eigen_false`: at level N ≥ 2 the period-N expansion forces a₁ = 0, so no `IsNormalisedEigenform` exists;
- `fc_level_one_false`: at level 1 every weight-2 cusp form is zero (Mathlib's dimension formula);
- `fc_modularity_false : ¬ modularityConjecture E` for every E over ℚ, and `fc_route_collapses`.

That is why `modularity1` above restates modularity with period-1 coefficients. Receipts: the same file and log.

### Strong BSD over ℚ: the full conjecture, attacked directly (12-11)

The campaign now targets the **whole strong BSD statement for every elliptic curve over ℚ**: rank equality,
finiteness of Sha, and the exact leading coefficient Ω·Reg·|Sha|·∏c_p / |E_tors|². Everything is in
`solve/strongbsd/` (see `TOWER.md` there).

- **A sorry-free strong-BSD target.** FormalConjectures' `StrongBSD` inherits an unproved Mordell–Weil
  instance. The estate rebuilds it word for word on Stoll's proved Mordell–Weil, and the kernel prints only the
  three standard axioms for it.
- **62 standalone kernel-clean declarations** (`tower/Tower.lean`, zero errors):
  - finite prime-power residue fields at every prime;
  - multiplicative local Euler factors and L-function, with a₁ = 1;
  - multiplicative twisted coefficients;
  - **|aₚ| ≤ q at every prime for every curve**, by a point count on the reduced curve: 1 ≤ #Ẽ(𝔽_q) ≤ 2q+1;
  - prime-power growth |a_{pʲ}| ≤ 2ʲpʲ from the local recurrence;
  - a_{pᵏ} read off the Euler product as the local coefficient, and the local three-term recurrence itself;
  - |aₙ| ≤ n² and absolute convergence for Re s > 3;
  - **every meromorphic continuation of L(E, s) has finite order at s = 1**;
  - **the canonical height exists, obeys the exact parallelogram law, and vanishes only on torsion; the Néron–Tate pairing is symmetric and bilinear**;
  - **the regulator of every elliptic curve over ℚ is nonzero**;
  - **the period of every elliptic curve over ℚ is nonzero** (including integrability of 1/√F);
  - finite rational torsion;
  - the identity theorem for infinite order.
- **The frozen whole proof** `fullBSD_Q` is worked branch by branch on the kernel (fires fz2–fz82). Its remaining
  obligations are named in `TOWER.md`.

### Rank exactly 2, proved for eight curves

| curve | receipt |
|---|---|
| y² = x³ − p²x for p = 137, 257, 313, 353, 457, 761 | `solve/gapiso/rankfam/` |
| E41 | rank at least 2 in `solve/gapiso/E41Rank.lean`; exactly 2 inside `E41Final6.lean` |
| E34 (y² = x³ − 1156x) | `solve/gapiso/E34Full.lean` |

Each proof combines the 2-descent bound (Selmer 16), two independent points and Mordell–Weil. The rank-0 proofs for
n = 11, 19, 43, 59 and 67 are in `solve/gapiso/rank0fam/`.

## How the rank-2 proof works

1. **The modular form.** f32 = η(4z)²η(8z)² is modular on Γ0(32). The period law of its primitive holds at every
   rational cusp (`prim32/Per32.lean`).
2. **f32 is a theta series.** Jacobi's and Gauss's identities are proved over ℂ by a finite q-binomial, then a finite
   triple product, then a limit (`jtp/JacobiGauss.lean`). So f32 equals the Gaussian theta double sum with no
   hypotheses (`F32Theta.lean`). It is then regrouped into a q-series (`F32QExp.lean`). Its coefficients match E32's
   through `FibHc.fib_eq_hc`, which is three finite bijections.
3. **From the L-value to the Farey sum.** Birch's twist on rays and the central-value link turn Λ(1) for the twisted
   curve into a χ-weighted Farey sum (`link41/`).
4. **Λ(1) = 0.** An exact integer certificate on the 48 cosets of Γ0(32) makes that Farey sum zero
   (`fareylink/`, `farey41/`).
5. **Order 2.** A symmetric functional equation together with a certified Λ''(1) ≥ 200 gives order exactly 2.
6. **Rank 2.** A 2-descent gives Selmer 16, two independent points are exhibited, and Mordell–Weil holds, so the rank
   is exactly 2.

The rank-0 and rank-1 closes run the same way: a kernel functional equation, a certified head/tail bound on the
central value, and a descent with an explicit point. For rank 0, positivity is certified by weighted block integrals.

## The certificate engine (measured, scripts included)

| measurement | result | receipt |
|---|---|---|
| primes p ≡ 1 mod 8, p < 1000: certificate exists ⇔ PARI analytic rank 2 | 37/37 | `gapiso/farey41/sweep.sh`, `sweep_run.log` |
| odd squarefree n < 1000: certificate exists ⇔ L(E_n, 1) = 0 | 403/403. 239 have certificates (205 rank 1, 34 rank 2); 164 are obstructed, all rank 0 | `gapiso/farey41/sweepK.sh`, `sweepK_run.log` |
| rank-0 obstruction equals Tunnell's (A − 2B)²/16, on two fixed 4-vertex directions | 62/62 for n < 400 | `gapiso/farey41/tunnell_test.py`, `tunnell400.log`, `resdirs.log` |
| Farey certificates in Lean | n = 41, 137, 257, 313, 353, 457, 761 | `gapiso/fareylink/` |

All paths in this table are under `solve/`.

## What is in the vault

| folder | what it holds |
|---|---|
| `oracle/evidence/lts-arena-20261128/weakbsd/race/` | The race lanes of 11-30 to 12-01: E32, the 32a class and E5, plus the universal-route and modular-law rounds. |
| `.../weakbsd/solve/` | Every /solve campaign: the 36a class, C27, E9, the E5 family closes, and `gapiso/` (rank 2, the frozen target, the engine). |
| `solve/gapiso/whole/` | The whole-proof shots of the frozen `Rat_weakBSD_whole`, S105–S115, each with its kernel log; `HoleProbe.lean`; `runlogs/`. |
| `.../weakbsd/repo/` | The lefttosolve arena's weakBSD proof tree. |
| `.../weakbsd/lintroot/` | The arena lint root. |
| `.../weakbsd/box-src/` | Sources from the Vast box: `root/arena` (755 files), `root/claude-solve` (175 files) and GPT-6's `root/work` (5,808 files, 486 dated campaign folders). Binaries, venvs, `.git` and zips are left out. |
| `oracle/evidence/bsd-positive-rank-20261130/` | The positive-rank family-FE campaign. |

The full 55 MB box tarball is fingerprinted, not copied: its sha256 is in `RESCUE-TARBALL.sha256` and
`DATA-MANIFEST.json`. One 100k-row coefficient table, E2605, is fingerprinted the same way.

## Boundaries

- **Still open.** The universal `Rat.weakBSD`, covering every elliptic curve over ℚ, remains the open Clay problem.
  What is proved here is the 20 curves, the classes, the general regions and the two-input reduction above. Of the two
  inputs, modularity is a theorem not yet formalized; analytic order = rank is known for analytic rank 0 and 1
  (Gross–Zagier, Kolyvagin) and open from rank 2 on, which is exactly where the 5 curves above are closed one by one.
- **Public overlap found 2026-12-03.** GPT-6's Stage 2 pass 6 (PR #5) found a public December 1, 2026 Lean rank-two E41
  package and an E137/145/194 package. The exact comparison (claim, method, source, date) is open; see that PR's
  `PASS6_FRESH_KERNEL_REPLAYS.md`.
- **Prior work.** A search on 2026-12-02 found no complete proof-assistant proof of weak BSD for any specific curve:
  - The nearest is `github.com/wwwourstudio/bsd-389a1-lean-audit`, for 389a1 at rank 2. It keeps the Selmer bounds,
    the rank and the analytic vanishing as open obligations.
  - A May 2026 Lean project links BSD formulas for 27 curves, but on two existence axioms, and its author states it is
    not a proof (qiita.com/nanashi8).
  - The nearest non-formal result is arXiv:1010.2431, which proves the BSD formula computationally for rank ≤ 1 and
    conductor below 5000. It reaches neither rank 2 nor a proof-assistant check.
- **Build environment.** The E41/E137 builds import modules from the shared workspace: FamHB, E13Base, GPT's Farey
  checks and GPT's height modules. Their sources are in `box-src/`.

## Replay

Compiles run on a Vast box: Lean 4.33.1, formal-conjectures commit 9097e2f9.

- Mathlib-only files: `solve/gapiso/fire.sh <file>`.
- Estate-chain files: `solve/gapiso/c41_build4.sh <file>`.

Each prints `LEAN_RESULT ... CLEAN` together with the `#print axioms` lines. The `.out` and `.log` files beside each
proof are the original compiler output.
