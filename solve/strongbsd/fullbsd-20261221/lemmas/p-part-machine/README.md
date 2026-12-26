# The p-part machine: from the main conjecture to Sha, kernel-checked

Two lines of work, 157 Lean files, every one with the kernel's own reply beside it (`*.kernel.txt`). Every printed
theorem reads `[propext, Classical.choice, Quot.sound]`: 246 distinct theorems in `iwasawa/`, 71 in `selmer/`. There are
no `sorry` and no errors. The files are pinned to Lean `v4.34.1`, Mathlib `d13f23b7`, openai/math `25d68c07`
([REPLAY.md](../../../../../REPLAY.md)).

## The headline: the p-part of BSD from the Iwasawa main conjecture, end to end

[`iwasawa/I149_end_to_end.lean`](iwasawa/I149_end_to_end.lean) is one file of 177 declarations. Its theorem
`end_to_end_p_part` starts from the Mazur–Tate elements θ_n in Λ = ℤ_p⟦T⟧, compatible modulo ω_n = (1+T)^{p^n} − 1,
with common trivial-character value c ≠ 0. **It constructs the p-adic L-function L_p ∈ Λ with L_p(0) = c.** If the two
divisibilities of the main conjecture hold for that L_p (Kato: char X | L_p; Skinner–Urban: L_p | char X), together
with Greenberg's condition that X has no nonzero finite Λ-submodule, it proves

  v_p(#Sha(E/ℚ)[p^∞]) + v_p(#coker of control) = v_p(c) + v_p(#ker of control).

For the curve's own modular symbol, [`iwasawa/I150b_curve_mtt.lean`](iwasawa/I150b_curve_mtt.lean) proves
`curve_mtt_theta_trivial`: c = (1 − 1/α)² · `symbol S f`. That is the same modular symbol that appears in the frozen
theorem's formula goal.

## What is in the chain (each row: file, theorem)

| Step | Theorem | File |
|---|---|---|
| Λ = ℤ_p⟦T⟧ is (p,T)-adically complete (not in Mathlib) | `lambda_isAdicComplete`; (p,T)^n = J_n exactly: `mLam_pow_eq` | I136_lambda_complete, I135b_lambda_Jn_le, I134c_lambda_hausdorff |
| Weierstrass structure of p-adic L-functions in Λ; μ and λ invariants | `padic_weierstrass_structure`, `mu_split_unique`, `lambda_is_rank` | I66, I67b, I69 |
| Mazur's Euler-characteristic formula for torsion Λ-modules | `mazur_euler_formula`, `mazur_euler_char` | I110b, I128b |
| Kato direction: char X ∣ L ⇒ #ker ≤ #coker · p^{v(L(0))} | `euler_bound_of_char_dvd` | I128b |
| Skinner–Urban direction: L ∣ char X ⇒ the reverse | `euler_bound_of_dvd_char` | I129b |
| Complete Nakayama (not in Mathlib) | `complete_nakayama` | I120c |
| The compact Iwasawa module X = Sel^∨ is finitely generated | `dual_finite_of_finite_socle` | I137b |
| Duality: #ker t = #coker t^∨, #coker t = #ker t^∨; #Hom(F,ℚ/ℤ) = #F | `dual_cards`, `killedCharsEquiv`, `cokerDualEquiv`, `card_chars` | I138, I116d, I117b, I118d |
| Both divisibilities ⇒ #Sel^Γ = #Sel_Γ · p^{v(L(0))} exactly | `sel_main_conjecture_euler` | I139 |
| Greenberg's condition ⇒ Sel_Γ = 0 | `coinv_trivial_of_no_finite` | I141 |
| #H¹_cont(Γ, B) ≤ #B^Γ for procyclic Γ | `H1_card_le` | I142 |
| The rank-0 p-part as an identity, and both Sha inequalities | `p_part_formula_greenberg`, `p_part_valuation`, `sha_p_upper`, `sha_p_lower` | I141, I145, I142, I143 |
| Prime-by-prime assembly into real inequalities | `le_of_padicVal_le`, `eq_of_padicVal_eq`, `sha_le_of_p_parts`, `le_sha_of_p_parts` | I144 |
| Mazur–Tate–Teitelbaum measure: distribution, mass on ℤ_p^× = (1 − 1/α)² λ(0), every level | `mtt_distribution`, `mtt_units_sum`, `mtt_theta_trivial` | I146, I147 |
| ω_n ∈ (p,T)^{n+1} (Kummer), compatible systems have a limit in Λ, L_p(0) | `omegaN_mem`, `compatible_limit`, `Lp_of_compatible` | I148 |
| The T_p relation on the curve's cusp symbols at a prime | `cuspSym_hecke_prime`, `index_prime_sum` | I150b |
| Inflation–restriction, cyclic and procyclic H¹, snake bounds for control | `inflation_restriction_core`, `crossed_coboundary_of_topgen`, `control_bounds` | I59b, I60b, I61, I62, I64, I65 |

## The Selmer side (session 54ad0256)

| Step | Theorem | File |
|---|---|---|
| The continuous-cohomology connecting map and the six-term exact sequence | `delta`, `exact_A` … `exact_H1B` | SEL1 |
| The Kummer map for an elliptic curve; E(K) ≃ E(K̄)^{G_K} | `kummerEC_injective`, `EKequivInv` | SEL2 |
| **0 → E(K)/nE(K) → Sel⁽ⁿ⁾(E/K) → Ш(E/K)[n] → 0, with no hypothesis, over any field of characteristic 0 (ℚ included)** | `ec_descent_sequence`, `ebar_divisible` | SEL3, SEL4, SEL5 |
| Ш and the Selmer groups map up any extension and any tower | `resBC_sha`, `torsRes_selmer`, `selTow` | SEL6, SEL7, SEL8, SEL10 |
| **Mazur's control theorem over any ℤ_p-extension: #ker ≤ p^{2k}, #coker ≤ #ker γ** | `ec_control_Zp_galois` | SEL9, SEL11, SEL12, SEL13 |
| H²(Γ_n, ·) = 0 for split ℤ_p-extensions; G_K = N ⋊ ℤ_p | `resInv_surjective_split`, `splitOfZp` | SEL12, SEL13 |
| The local kernel down to finite coefficients | `ec_local_kernel`: #ker ≤ m² · #Q_w | SEL14 |

## What the chain takes as input

These are hypotheses of the theorems above, written out in Lean:
- Kato's and Skinner–Urban's divisibilities for the constructed L_p, and Greenberg's no-finite-submodule condition, at the prime p;
- the finiteness of the local points defect Q_w = E(L_∞,w)/(E(L) + m·E(L_∞,w)), which supplies the Tamagawa and reduction terms;
- the realization of the Mazur–Tate elements as compatible elements of Λ/ω_n through ℤ_p[Γ/Γ^{p^n}].

## Check it yourself

From the pinned workspace in [REPLAY.md](../../../../../REPLAY.md):

```sh
lake env lean solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I149_end_to_end.lean
lake env lean solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I150b_curve_mtt.lean
```

The first prints `'end_to_end_p_part' depends on axioms: [propext, Classical.choice, Quot.sound]`. The second needs the
openai/math modules `Modular.Integral` and `Modular.Hecke`, and prints the same for `curve_mtt_theta_trivial`.
`SHA256SUMS` lists every file in this folder.
