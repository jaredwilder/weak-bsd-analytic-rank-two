# Weak BSD, kernel-checked: 17 elliptic curves at ranks 0, 1 and 2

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

### Seventeen curves with unconditional weak BSD

| rank | curve(s) | theorem | receipt (sha256 prefix) |
|---|---|---|---|
| **2** | y² = x³ − 1681x (n = 41) | `E41_weakBSD_final` | `solve/gapiso/E41Final6.lean` (2b947484d515517c) |
| **2** | y² = x³ − 18769x (n = 137) | `E137_weakBSD_final` | `solve/gapiso/e137final/E137Final_c.lean` (516271220740d394) |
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
n ≡ 5 mod 8 below 65, and the first two curves of analytic rank 2.

- **Rank 2 (E41, E137)** are, to our search on 2026-12-02, the first complete proof-assistant proofs of weak BSD at
  analytic rank 2.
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
| `.../weakbsd/repo/` | The lefttosolve arena's weakBSD proof tree. |
| `.../weakbsd/lintroot/` | The arena lint root. |
| `.../weakbsd/box-src/` | Sources from the Vast box: `root/arena` (755 files), `root/claude-solve` (175 files) and GPT-6's `root/work` (5,808 files, 486 dated campaign folders). Binaries, venvs, `.git` and zips are left out. |
| `oracle/evidence/bsd-positive-rank-20261130/` | The positive-rank family-FE campaign. |

The full 55 MB box tarball is fingerprinted, not copied: its sha256 is in `RESCUE-TARBALL.sha256` and
`DATA-MANIFEST.json`. One 100k-row coefficient table, E2605, is fingerprinted the same way.

## Boundaries

- **Still open.** The universal `Rat.weakBSD`, covering every elliptic curve over ℚ, remains the open Clay problem.
  What is proved here is the 17 curves, the classes and the general regions above.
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
