# Dated disclosure — kernel-checked weak BSD at analytic rank 2, and a family certificate engine

**Inventor / discoverer:** Jared Wilder. **Date:** 2026-12-02. **Built in:** session 3a7a56a6 (Claude Opus 5.5),
on the estate's Lean/FormalConjectures stack, with pieces from the peer GPT-6 box (Farey-check module, height
modules, E13Base family closes).

## What exists now that did not exist before

1. **Weak BSD for an elliptic curve of analytic rank 2, kernel-checked with no `sorry`.**
   `E41_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD R2n41.E` for y² = x³ − 1681x
   (box `/root/arena/solve/c41/E41Final6.lean`, sha256 2b947484d515517c…, axioms
   `[propext, Classical.choice, Quot.sound]`). The statement is FormalConjectures' own `WeakBSD`.
2. **A second one by the same chain.** `E137_weakBSD_final` for y² = x³ − 137²x
   (box `/root/claude-solve/bridgefam/E137Final_c.lean`, sha256 516271220740d394…, same three axioms).
3. **General theorems (any elliptic curve over ℚ), all standard axioms only:**
   - `weakBSD_rank_of_descent` — every rank r: analytic order r, r ≤ rank, full 2-torsion, #E/2E ≤ 4·2^r ⇒ WeakBSD.
   - `weakBSD_rank_two_of_bridge_descent` — rank 2 from a symmetric completed L-function (L(1) = 0,
     Λ''(1) ≠ 0), full 2-torsion, #E/2E ≤ 16, two independent points; order and rank both derived.
   - `weakBSD_order_template`, `weakBSD_rank_zero_template`, `weakBSD_rank_one_template`.
4. **The frozen problem statement with general regions discharged.** `Rat_weakBSD_frozen12` (FormalConjectures'
   `Rat.weakBSD` verbatim) compiles OPEN at exactly one `sorry` — "the analytic order of an analytic-at-1
   continuation equals the rank" — after discharging: the E41, E5, E9 classes, E32 by minimal models, every-rank
   descent, and the general rank-2 bridge machine. `Rat_weakBSD_frozen_E137` does the same with E137's class.

## The analytic chain (the part that was the wall)

f32 = η(4z)²η(8z)² is proved modular on Γ0(32); its primitive's period law at every rational cusp is proved; the
Jacobi and Gauss identities are proved (finite q-binomial ⇒ finite triple product ⇒ limit, all over ℂ); hence
f32 = the Gaussian theta double sum unconditionally; regrouping gives f32's q-expansion; and an integer identity
proved by three finite bijections (`FibHc.fib_eq_hc`) matches its coefficients to E32's. Birch's twist on rays and
the central-value link then reduce Λ(1) = 0 for the twist to an **exact integer certificate** on the 48 cosets of
Γ0(32).

## The certificate engine (measured)

| measurement | result | receipt |
|---|---|---|
| primes p ≡ 1 mod 8, p < 1000: certificate exists ⇔ PARI analytic rank 2 | 37/37 | `gapiso/farey41/sweep.sh` |
| odd squarefree n < 1000: certificate exists ⇔ L(E_n, 1) = 0 | 403/403 (239 cert: 205 rank 1 + 34 rank 2; 164 obstructed, all rank 0) | `gapiso/farey41/sweepK.sh` |
| rank-0 obstruction = c(n)·v_{n mod 8} on 4 Farey vertices, \|c(n)\| = Tunnell's (A − 2B)²/16 | 62/62 (n < 400), 2 directions | `tunnell_test.py`, `resdirs.py` |
| Farey certificates in Lean (CLEAN) | n = 41, 137, 257, 313, 353, 457, 761 | `fareylink/` |
| rank = 2 in Lean (CLEAN, Mordell–Weil inside) | p = 137, 257, 313, 353, 457, 761 | `rankfam/` |

## Scope

The universal `Rat.weakBSD` (every elliptic curve over ℚ) remains the open Clay problem; this record covers the
curves and regions above.
