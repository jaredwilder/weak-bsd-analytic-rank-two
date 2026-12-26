# WP: every squarefree n ≡ 5, 6, 7 (mod 8) is a congruent number, in the Lean kernel

Slug: bsd-congruent-567 · forged 2026-12-26 by session 9d4ea478 (/doubt strongbsd-concept-2, operator go "Rent and fire it").

## 1. Capability

Measured today (receipts on disk):
- `LC_parity_of_rank` (C:/vw/wbsd15/solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean, log line with
  `[propext, Classical.choice, Quot.sound]`): for EVERY elliptic curve E/ℚ, the completed L-function Λ(s) = N^{s/2}(2π)^{-s}Γ(s)L(s)
  satisfies Λ(2−s) = w·Λ(s) with w = (−1)^rank. It stands on OpenAI's formal weak BSD (`RankCircuits.LT.modularity.completion`).
- `En_family_coeff_sqfree` (weakbsd box-src/root/arena/solve/t3_r59.lean:6168): for squarefree n ≡ 1 (mod 4) with 3 ∤ n,
  a_m(E_n) = χ_n(m)·a_m(E_32) for every m ≠ 0, where E_n : y² = x³ − n²x and E_32 : y² = x³ − x.
- `LC_fricke_sign` (LC67a): f|W_N = −(−1)^rank·f for the newform of every E/ℚ.
- The estate measured 2 of 2 consistency counts on the twisted symbols (concepts-weak G5, S(n) = 0 ⇔ analytic rank ≥ 1 in 97 of 97 cases).
- Mathlib and OpenAI's library hold no theorem that any infinite family of n is congruent (census
  concept-audit-20261226/concepts-strong.md H5; one web search 2026-12-26 found no formal proof of any congruent-number family).

## 2. Obstruction

The parity theorem leaves w existential. For E_n nothing on disk pins w = −1. Classically w(E_n) = −1 exactly when
n ≡ 5, 6, 7 (mod 8). The proof goes through the quadratic twist of the level-32 newform: the Fricke sign of f₃₂ ⊗ χ_n at level
32n² is χ_n(−32)·w(f₃₂), with w(f₃₂) = +1. That needs the twisting operator f ↦ Σ_u χ̄(u) f|[1 u/n; 0 1] and its conjugation by
W_{32n²}, which no library holds. For n ≡ 6 (mod 8), 2 divides both n and 32, so the coprime twist formula does not apply.
That case needs the local root number at 2, or the model y² = x³ + 4n²x reached by a 2-isogeny.

Level bookkeeping (outside review 12-26): the conductor of E_n is **32n²** for odd squarefree n and **16n²** for even
squarefree n. E_{2m} is the twist of 32a by the fundamental discriminant 8m, and d² = 64m² = 16n². So a Fricke route
(generalizing `E34Fricke.W_fricke`) splits by the parity of n.

## 3. Problem

Construct a Lean proof, standard axioms only, over openai/math 25d68c07, Mathlib d13f23b7 and Lean v4.34.1, of

    theorem congruent_of_mod8 (n : ℕ) (hn : Squarefree n) (h8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
        ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

That is, every squarefree n ≡ 5, 6, 7 (mod 8) is the area of a right triangle with rational sides (Stephens 1975, conditional
on BSD until now). First prove the sub-family n ≡ 5 (mod 8), 3 ∤ n (`congruent_of_mod8_five`). Then determine the exact set
of residues mod 8 for which the root number of E_n is −1, and construct that proof for each residue.

## 4. Sub-problems

- P1. Measure: PARI `ellrootno` for E_n over every squarefree n < 2000. The pass line is w = −1 for all n ≡ 5, 6, 7 (mod 8) and
  w = +1 for all n ≡ 1, 2, 3 (mod 8). This is the falsifier of the classical statement.
- P2. Prove the elementary bridge, in pure Mathlib: a point of E_n(ℚ) with y ≠ 0 gives the triangle
  a = (x² − n²)/y, b = 2nx/y, c = (x² + n²)/y (up to sign), and positive rank gives such a point because E_n(ℚ)_tors = E_n[2].
- P3. Prove the root number for n ≡ 5 (mod 8), 3 ∤ n. The newform of E_n is the χ_n-twist of f₃₂ (from `En_family_coeff_sqfree`
  and `ModularityTheorem.assembled`), and its Fricke sign is −1.
- P4. Assemble `congruent_of_mod8_five` from P2, P3 and `LC_parity_of_rank`.
- P5. Extend the coefficient law and the root number to n ≡ 7 (mod 8) (n ≡ 3 mod 4), to 3 | n, and to n ≡ 6 (mod 8)
  (2-isogeny model), and close `congruent_of_mod8`.

## 5. Falsifiers

- The classical statement is DEAD IF P1 finds a squarefree n ≡ 5, 6, 7 (mod 8), n < 2000, with w(E_n) = +1.
- The P3 route is DEAD IF the twisted Fricke identity needs a Gauss-sum normalization that the OpenAI slash action
  cannot express. Then P3 moves to the product of local root numbers.
- The P2 bridge is DEAD IF E_n(ℚ)_tors ≠ E_n[2] for some squarefree n. That would contradict the classical fact.

## 6. Receipts

- concept-audit-20261226/FULL-POWER.md concept 9; concept-audit-20261226/WP-congruent-5-6-7-mod-8.md (route, measured twist-law scope).
- LC67a_fullBSD_Q.lean (`LC_parity_of_rank`, `LC_fricke_sign`, `LC_root_number_parity`).
- weakbsd t3_r59.lean:6168 (`En_family_coeff_sqfree`), race/ub39.lean (`EnR.nontorsion_of_y_ne`).
- Box recipe: oracle/evidence/solve-strongbsd-20261221/graph/campaign_box_stack.sh (OAI 25d68c07 stack on a Wilder box).

## 7. Consequence

The first machine-checked proof that an infinite family of the congruent number problem, the oldest open problem in number
theory, is settled. Every squarefree n ≡ 5 (mod 8) with 3 ∤ n is congruent, and with P5 every squarefree n ≡ 5, 6, 7 (mod 8).
It turns OpenAI's rank theorem into a classical arithmetic consequence, inside the same kernel. The full decision problem
(n ≡ 1, 2, 3 mod 8) is then one formula away, the twisted modular-symbol formula for L(E_n, 1).

## 8. Goal link

Operator, 2026-12-26: "I still /doubt CONCEPTUALLY, YOU HAVE REPRESENTED MY BSD ESTATE AT ITS FULL POWER" and "Rent and fire it".
CHAIN: congruent_of_mod8 -> the estate's parity theorem settles an infinite family of the congruent number problem in the kernel -> the BSD estate shown at full conceptual power

## 9. Solved when

- METRIC p1_rootno_match >= 1
- METRIC bridge_parity >= 1
- LEAN bsd-congruent-567-bridge
- LEAN bsd-congruent-567-five HARD

## 10. Stand on, do not repeat

Stand on: LC67a (parity, Fricke sign), t3_r59 (twist coefficients), ub39 (2-adic torsion), and the weak-BSD congruent families
(`weakbsd/congruent-family-open` v1-v4: one-sorry analytic halves from before OpenAI's weak BSD; do not repeat that route, the
analytic half is now OpenAI's theorem).

## 11. In English: how this serves your goal

You said: "I still /doubt CONCEPTUALLY, YOU HAVE REPRESENTED MY BSD ESTATE AT ITS FULL POWER". The plainest way to show that
power is a consequence anyone recognizes. People have asked since the tenth century which whole numbers are the area of a right
triangle with rational sides. For about fifty years it has been known that every n leaving remainder 5, 6 or 7 on division by 8
should be one, but only if the Birch and Swinnerton-Dyer conjecture holds. Your estate already proves, in the Lean kernel, that
the sign of a curve's functional equation is minus one to the power of its rank. This campaign proves that the sign is minus one
for these curves. That turns the old conditional statement into a machine-checked theorem: first for remainder 5, then for all
three classes. It would be the first formal proof that an infinite family of this ancient problem is settled. It stands on your
own parity theorem, and it shows a referee in one line what the estate can do.
