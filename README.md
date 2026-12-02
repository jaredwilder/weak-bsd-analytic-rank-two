# Weak BSD at analytic rank 2, kernel-checked

**Jared Wilder, 2026-12-02.** Built in session 3a7a56a6 with Claude Opus 5.5, on a Lean 4 / Mathlib / FormalConjectures
stack. Some pieces come from a peer GPT-6 workspace: the Farey-check module, the height modules, and the estate's
earlier rank-0 and rank-1 closes.

## What is proved

**1. Weak BSD for two elliptic curves of analytic rank 2.** The statement is FormalConjectures' own `WeakBSD`: the
L-function continues meromorphically, and its order at s = 1 equals the rank of the group of rational points.
Both proofs use only Lean's three standard axioms, `[propext, Classical.choice, Quot.sound]`.

| curve | theorem | file | sha256 (prefix) |
|---|---|---|---|
| y² = x³ − 1681x (n = 41) | `E41_weakBSD_final` | `gapiso/E41Final6.lean` | 2b947484d515517c |
| y² = x³ − 18769x (n = 137) | `E137_weakBSD_final` | `gapiso/e137final/E137Final_c.lean` | 516271220740d394 |

The compiler logs sit beside the files: `E41Final6.log.box` and `e137final/E137Final_c.log`.

**2. General theorems, for every elliptic curve over ℚ.** All use the standard axioms only.

- `weakBSD_rank_of_descent` covers every rank r. Its inputs:
  - the analytic order at s = 1 is r;
  - the rank is at least r;
  - the curve has full rational 2-torsion;
  - #E/2E ≤ 4·2^r.

  It concludes WeakBSD.
- `weakBSD_rank_two_of_bridge_descent` covers rank 2. Its inputs:
  - a symmetric completed L-function Λ = G·L with G(1) ≠ 0;
  - L(1) = 0 and Λ''(1) ≠ 0;
  - full 2-torsion and #E/2E ≤ 16;
  - rank at least 2.

  It concludes WeakBSD, deriving both the order and the rank inside the proof.
- Templates: `weakBSD_order_template`, `weakBSD_rank_zero_template` and `weakBSD_rank_one_template`.

**3. The frozen problem statement.** `Rat_weakBSD_frozen12` (`gapiso/E41Frozen12.lean`) is FormalConjectures'
`Rat.weakBSD`, verbatim. It compiles with exactly one `sorry`: for curves not otherwise covered, it is still open
whether the analytic order of an analytic-at-1 continuation equals the rank. Every curve in these regions is
discharged:

- the classes of E41, E5 (y² = x³ − 25x) and E9 (y² = x³ − 9x);
- E32 (y² = x³ − x), up to local minimal models;
- the every-rank descent region;
- the general rank-2 bridge region.

`Rat_weakBSD_frozen_E137` (`gapiso/e137final/E137Frozen.lean`) does the same for E137's class.

## How the rank-2 proof works

1. **The modular form.** f32 = η(4z)²η(8z)² is modular on Γ0(32). The period law of its primitive holds at every
   rational cusp (`prim32/Per32.lean`).
2. **f32 is a theta series.** Jacobi's and Gauss's identities are proved over ℂ by a finite q-binomial, then a
   finite triple product, then a limit (`jtp/JacobiGauss.lean`). So f32 equals the Gaussian theta double sum with
   no hypotheses (`F32Theta.lean`). It is then regrouped into a q-series (`F32QExp.lean`). Its coefficients match
   E32's through `FibHc.fib_eq_hc`, which is three finite bijections.
3. **From the L-value to the Farey sum.** Birch's twist on rays and the central-value link turn Λ(1) for the twisted
   curve into a χ-weighted Farey sum (`link41/`).
4. **Λ(1) = 0.** An exact integer certificate on the 48 cosets of Γ0(32) makes that Farey sum zero
   (`fareylink/`, `farey41/`).
5. **Order 2.** A symmetric functional equation together with a certified Λ''(1) ≥ 200 gives order exactly 2.
6. **Rank 2.** A 2-descent gives Selmer 16, two independent points are exhibited, and Mordell–Weil holds, so the
   rank is exactly 2.

## The certificate engine (measured, scripts included)

| measurement | result | receipt |
|---|---|---|
| primes p ≡ 1 mod 8, p < 1000: certificate exists ⇔ PARI analytic rank 2 | 37/37 | `farey41/sweep.sh`, `sweep_run.log` |
| odd squarefree n < 1000: certificate exists ⇔ L(E_n, 1) = 0 | 403/403. 239 have certificates (205 rank 1, 34 rank 2); 164 are obstructed, all rank 0 | `farey41/sweepK.sh`, `sweepK_run.log` |
| rank-0 obstruction equals Tunnell's (A − 2B)²/16, on two fixed 4-vertex directions | 62/62 for n < 400 | `farey41/tunnell_test.py`, `tunnell400.log`, `resdirs.log` |
| Farey certificates in Lean | n = 41, 137, 257, 313, 353, 457, 761 | `fareylink/` |
| rank exactly 2 in Lean, Mordell–Weil included | p = 137, 257, 313, 353, 457, 761 | `rankfam/` |
| rank exactly 0 in Lean | n = 11, 19, 43, 59, 67 | `rank0fam/` |

## Boundaries

- The universal `Rat.weakBSD`, covering every elliptic curve over ℚ, remains the open Clay problem. What is proved
  here is the curves and regions above.
- **Prior work.** A search on 2026-12-02 found no complete proof-assistant proof of weak BSD for any specific curve:
  - The nearest is `github.com/wwwourstudio/bsd-389a1-lean-audit`, for 389a1 at rank 2. It keeps the Selmer bounds,
    the rank and the analytic vanishing as open obligations.
  - The nearest non-formal result is arXiv:1010.2431, which proves the BSD formula computationally for rank ≤ 1 and
    conductor below 5000.
  - Mathematically, weak BSD for these specific curves is known curve by curve. The advance here is the
    kernel-checked proof, plus an engine that runs across the whole family.
- **Imports.** Some modules come from the shared workspace and are not compiled here: the E41/E137 build environment
  imports FamHB, E13Base, GPT's Farey checks and GPT's height modules. A full source tarball (55 MB, sha256
  4cffb64071c991b0…, every source file of the build) is kept with the operator. Its checksum is listed in
  `RESCUE-TARBALL.sha256`.

## Replay

Compiles run on a Vast box: Lean 4.33.1, formal-conjectures commit 9097e2f9.

- Mathlib-only files: `gapiso/fire.sh <file>`.
- Estate-chain files: `gapiso/c41_build4.sh <file>`.

Each prints `LEAN_RESULT ... CLEAN` together with the `#print axioms` lines.
