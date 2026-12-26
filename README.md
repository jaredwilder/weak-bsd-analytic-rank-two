# The Birch and Swinnerton-Dyer conjecture in Lean 4

**Jared Wilder · Formal arithmetic geometry · Lean 4**

![Birch and Swinnerton-Dyer research program](docs/bsd-overview.svg)

The Birch and Swinnerton-Dyer conjecture is one of the seven Clay Millennium Prize Problems. For an elliptic curve it predicts two things: how many independent rational points the curve has, and the exact leading coefficient of its $L$-function at $s=1$:

$$
\lim_{s\to1}\frac{L(E,s)}{(s-1)^r}
=\frac{\Omega_E\,\mathrm{Reg}(E)\,\lvert\text{Ш}(E)\rvert\,\prod_p c_p}
{\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}.
$$

**This repository builds the modern programme for the Birch and Swinnerton-Dyer conjecture inside the Lean kernel, around Google DeepMind's word-for-word statement of strong BSD over $\mathbb Q$.** Its three pillars are in the kernel: the modular-symbol side (Manin, Drinfeld, Eichler–Shimura), the Selmer and Iwasawa side (descent, Mazur's control theorem), and the $p$-adic $L$-function side (Mazur–Tate–Teitelbaum). The deductions that join them are kernel-checked too. Together they prove rationality at rank 0 for every elliptic curve over $\mathbb Q$, and they isolate the one place where all known mathematics stops.

## The ideas, at their real size

1. **Strong BSD localizes.** For every $E/\mathbb Q$, strong BSD holds exactly when $L^{(r)}(E,1)/r!=t\,\Omega_E\,\mathrm{Reg}(E)$ for a rational $t$ with the BSD ratio's $p$-adic valuation at finitely many primes (`fullBSD_iff_core_bad`, no hypotheses). The conjecture splits into one global rationality statement plus one local statement per prime.
2. **$`L(E,1)/\Omega_E`$ is rational for every elliptic curve over $\mathbb Q$.** `LC_rank0_value_den_all`, standard axioms: $`L(E,1)=t\,\Omega_E`$ with $t\in\mathbb Q$, and the denominator of $t$ divides $`D\,(a_p-p-1)`$ for every prime $p\equiv1\pmod N$. This is the Manin–Drinfeld / Eichler–Shimura theorem, the rank-0 half of BSD rationality, in one theorem for every curve. It was built twice, independently: through the modular lattice inside the curve's own lattice ([LC67a](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean)), and through the real locus of $\wp$ (`S_symbol_rational`, [SOLVE7_36](solve/strongbsd/fullbsd-20261221/record-20261226/SOLVE7_36_fullBSD_Q.lean)).
3. **The analytic side of BSD is one modular form's moments.** At every rank $r$, $`\frac{\sqrt N}{2\pi}L^{(r)}(E,1)=M_r=\int_0^\infty(\log x)^r f(ix/\sqrt N)\,dx`$ (`LC_L_leading_integral`). The rank is the first $n$ with $`M_n\ne0`$ (`LC_rank_eq_first_moment`), and the root number is $(-1)^{\mathrm{rank}}$ (`LC_parity_of_rank`).
4. **The rank-two certificates of 2–3 December are the same idea, earlier.** E34's `certified_second_moment` ($`\int_1^\infty(\log t)^2 f\ge 6821/100`$) is the same integral as $`M_2`$ of `LC_L_leading_integral`, folded by the Fricke involution. The six analytic-rank-two curves are the general moment theory worked by hand, three weeks before it was written in general.
5. **The algebraic side of BSD, unconditional.** The descent sequence $0\to E(K)/nE(K)\to\mathrm{Sel}^{(n)}\to\text{Ш}[n]\to0$ with no hypothesis, Mazur's control theorem over any $\mathbb Z_p$-extension, and Mazur's Euler-characteristic formula for torsion $\Lambda$-modules (`mazur_euler`, SEL1–SEL14).
6. **The $p$-part of BSD from the Iwasawa main conjecture.** The curve's Mazur–Tate–Teitelbaum measure is a distribution with trivial-character value $`(1-1/\alpha)^2\{0,i\infty\}_f`$ (I150b). End to end (`end_to_end_p_part`, I149), Kato's and Skinner–Urban's divisibilities with Greenberg's condition give the exact $p$-part identity. The seams still named as hypotheses: the Mazur–Tate elements lie in $\Lambda$, the period normalization $`\Omega_f^+`$ against $`\Omega_E`$, and the points defect in the control map.
7. **Where all known mathematics stops, isolated exactly.** The whole proof owes four named statements (OM216a): rank-1 rationality (Gross–Zagier–Kolyvagin), the two $p$-part statements (Kato, Skinner–Urban), and rationality at rank $\ge2$. OpenAI's October 2026 preprint (not formalized) claims the exact formula at Selmer corank $\le1$. Rank $\ge2$ is where both the published literature and that preprint stop, and the six rank-two curves sit on that line.
8. **A specification science for famous conjectures.** `fc_modularity_false` proves the pinned FormalConjectures modularity statement false for every elliptic curve over $\mathbb Q$. The same discipline refuted about a dozen false, vacuous or circular statements inside this program before any could count.
9. **The congruent number problem.** With `LC_parity_of_rank` on OpenAI's weak BSD, "every squarefree $n\equiv5,6,7\pmod 8$ is a congruent number" (Stephens 1975, conditional on BSD until now) is one root-number lemma from a kernel proof. The campaign is live ([WP](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-congruent-567.md)). Its first theorems are kernel-checked on standard axioms with no hypotheses: for every $n>0$, **any rational point of infinite order on $y^2=x^3-n^2x$ gives a rational right triangle of area $n$** (`bsd-congruent-567-point`, through `-nontors` and `-bridge`). So the close is now exactly one fact: $y^2=x^3-n^2x$ has positive rank, which is what the parity theorem delivers once the root number is pinned. PARI confirms root number $-1$ exactly on $n\equiv5,6,7\pmod8$ for every squarefree $n<2000$.

**What is imported, what is built, what is assumed.** Imported from openai/math: modularity, weak BSD (analytic order = rank), finiteness of Sha, the $L$-function and its completion, modular symbols. Built here on the standard axioms: ideas 1–6 and 8 (except the hypotheses named in 6), the 21 curve theorems, heights and the regulator, compactness of $E(\mathbb Q_p)$ and finiteness of Tamagawa numbers. Assumed as named hypotheses: Gross–Zagier–Kolyvagin, and the Kato and Skinner–Urban divisibilities. Open: rationality at rank $\ge2$.

## The record, measured

**1,495 distinct theorems on the standard axioms, in 2,479 kernel logs in this repository.** The same lemmas are re-checked from scratch in every whole-proof file that uses them, so the logs carry 11,423 standard-axiom prints in all. The [theorem index](docs/THEOREM-INDEX.md) lists every one by its short name (1,432 short names) with the log that proves it.

| Area | Short names on standard axioms (1,432 in all) |
|---|---:|
| Weak BSD and curve theorems | 796 |
| The p-part machine | 313 |
| Other packages | 111 |
| Strong BSD record (all sessions) | 107 |
| Strong BSD lemmas | 56 |
| Strong BSD whole proofs | 49 |

**Where this stands.**
- **OpenAI's general proof** (19 December 2026) settles the rank half of BSD. Its own announcement says the leading coefficient is left undetermined in general ([report](https://thenextweb.com/news/openai-birch-swinnerton-dyer-rank-conjecture-proof)).
- **Google DeepMind's FormalConjectures** states strong BSD as `sorry`, tagged research-open (commit `3858303e`, `BSD.lean:186`).
- **Mathlib has no Tate–Shafarevich group, Selmer group or $p$-adic $L$-function** ([arXiv 2609.08431](https://arxiv.org/abs/2609.08431)).
- **This repository builds them in the kernel.** The Tate–Shafarevich group itself (`E.tateShafarevich`) and its finiteness are imported from openai/math; the Selmer groups, the descent sequence, Mazur's control theorem and the $p$-adic $L$-function in $\mathbb Z_p[[T]]$ are built here. It has:
  - strong BSD in DeepMind's own statement, proved equivalent to one rational number;
  - the whole proof at one kernel error, the order of Sha;
  - the descent sequence $0\to E(K)/nE(K)\to\text{Sel}^{(n)}\to\text{Ш}[n]\to0$ with no hypothesis;
  - Mazur's control theorem over any $\mathbb Z_p$-extension;
  - the $p$-adic $L$-function built in $\mathbb Z_p[[T]]$ from the curve's Mazur–Tate elements, with its trivial-character value;
  - the $p$-part of the formula derived from the main conjecture.
- **It stands on OpenAI's library.** The whole program behind it is 914 campaigns, 39,846 files and 11,862 Lean files (inventory of 2 December 2026, [receipt index](docs/receipt-index/README.md)).

**Everything we threw at the record:**

| Check | What it tests | Result |
|---|---|---|
| The statement is DeepMind's | Every lead proof file's definitions and statement block against the frozen file | Hash `5253e404f8a29b90` in every lead file, once normalized, character for character the frozen statement ([the record](#strong-bsd-over-q-the-whole-theorem)) |
| Axiom audit | Every `#print axioms` line in every kernel log, parsed | 1,495 distinct theorems (11,423 prints across files) on `[propext, Classical.choice, Quot.sound]` only |
| Where `sorryAx` appears | Every declaration whose receipt carries `sorryAx` | 1,590 distinct names carry `sorryAx`. One of them is the frozen theorem `fullBSD_Q`, printed 1,665 times in 1,662 logs (once in each whole-proof log; the s-series logs S54 and S61 print it 2 and 3 times), where the axiom marks the named open goals; the other 1,589 names are in work files |
| The frontier head | [LC67a](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) | 10,087 lines, no `sorry` in the source, 1 kernel error: the order of Sha |
| The p-part chain | [I149](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I149_end_to_end.lean) | 177 declarations, 0 errors, no `sorry`, standard axioms |
| Byte identity | `sha256sum -c` on vault main `b16cabe` | record 2,248 / 2,248; p-part machine 315 / 315 |
| Ledger coverage | Every strong-BSD win row in the VVC ledger, all sessions, against this tree | 628 of 724 vaulted; 12 are told on this page without a file the census can match ([the list](solve/strongbsd/fullbsd-20261221/record-20261226/CENSUS-told-not-vaulted.md)): 7 name files now in [told-files/](solve/strongbsd/fullbsd-20261221/record-20261226/told-files), 2 record a merged PR, 3 cite work receipts; 84 cite library modules, tool names or files never saved to disk (628 + 12 + 84 = 724) ([census](solve/strongbsd/fullbsd-20261221/record-20261226/CENSUS-now.txt)) |

## Theorem map: the main results, each with its file

Every result of weight 4 or 5 in the program's concept inventory (two independent readings of all sessions, 26 December), in plain words, with its status and the Lean file that holds it. Generated by `theorem_map.py` from the inventory; every link is resolved against this repository's file list.

| Result | Status | File |
|---|---|---|
| **Strong BSD = the bare leading-term formula** The FormalConjectures `StrongBSD E` is proved *equivalent* to: for every L-function of E, Re L^(r)(1)/r! = (#Sha·∏c_p/#tors²)·Ω·Reg. Forward direction uses OAI weak BSD + finite Sha + the whole proof; reverse uses the identity theorem (any two meromorphic cont | kernel-checked, standard axioms | [S5_IFF4a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF4a_fullBSD_Q.lean) |
| **Strong BSD = arithmetic of one rational number** Equivalent to: (i) the normalized leading coefficient t = L^(r)(1)/(r!·Ω·Reg) is rational, and (ii) v_p(t) = v_p(#Sha·∏c_p/#tors²) at every prime. Uses positivity + "two positive rationals with equal valuations at every p are equal". | kernel-checked, standard axioms | [S5_IFF5a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF5a_fullBSD_Q.lean) |
| **...and only finitely many primes matter** Sharpening of A2: the valuation identity is needed only at primes dividing t.num·t.den·q.num·q.den; all other primes are automatic (`S5_padic_zero'`). | kernel-checked, standard axioms | [S5_IFF6a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean) |
| **Everything but the formula is classical/proved: one-error whole proof** The whole proof of `fullBSD_Q` compiles with exactly one kernel error, the goal of `LC_leading_term_formula`: #Sha = Re L^(r)(1)·#tors²/(r!·Ω·Reg·∏c_p). Weak BSD and finite Sha are OAI imports; the rest (Ω>0, Reg>0, central facts, L(1) real, factorization, ran | kernel-checked; one kernel error, the formula itself | [LC67a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) |
| **Whole proof down to four named statements** OM216a: 4 kernel errors = 4 named holes, 0 errors inside attempts: (1) GZK twist identity (rank 1), (2) rank ≥ 2 rationality, (3) ℓ-part v_ℓ(t) = v_ℓ#Sha at ℓ ∤ #tors·∏c_p, (4) valuation identity at ℓ \ | kernel-checked; four named statements open | [OM216a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/record-20261226/OM216a_fullBSD_Q.lean) |
| **Conditional certificate: strong BSD from four sorry-declared inputs, 0 errors** COND50a: whole proof compiles with 0 errors and exactly 4 `sorry` warnings at four declarations; `#print axioms fullBSD_Q` = std + sorryAx. Inputs: real_periods_rational, iwasawa_control_p_part, gross_zagier_kolyvagin_twist, bsd_ratio_rational_rank_ge_two. | kernel-checked, conditional on named hypotheses | [COND50a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND50a_fullBSD_Q.lean) |
| **Rank-0 lattice comparison, for every E/Q** Every Γ0(N) loop's real modular symbol is a rational multiple of the curve's real period; hence L(E,1)/Ω ∈ Q. Proof: OAI `Twists.ratio` (two period vectors matching the same coefficient sequence have a *rational* plus-ratio) gives `symbol_plus_rat`; OAI `ellip | kernel-checked, standard axioms | [LCLib_ratio.lean](solve/strongbsd/fullbsd-20261221/record-20261226/LC/LCLib_ratio.lean) |
| **Both signs: minus-period comparison and one integer D** `Twists.ratio` with s = −1 gives `symbol_minus_rat`; together: one integer D with D·symbol(γ) in the curve's period lattice for every Γ0(N) loop (commensurability of the modular lattice with the curve lattice). | kernel-checked, standard axioms | [LCLib_minus.lean](solve/strongbsd/fullbsd-20261221/record-20261226/LC/LCLib_minus.lean) (`LC_modular_lattice_commensurable`) |
| **Curve-side real period via the real locus of ℘ (second, independent proof of the curve half)** u·Ω_C is a lattice point, by following the real branch of ℘: one real root gives Ω = u·2t₀; with three real roots the bounded oval {Ψ>0, x≤e₁} is exactly the image of one sweep of the shifted branch t ↦ ℘(u(t+iy₀/2)), so Ω = u·4t₀. Lattice conj-stable, real/im | kernel-checked inside a file with 3 errors elsewhere | [SOLVE7_36_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/record-20261226/SOLVE7_36_fullBSD_Q.lean) |
| **Analytic modular parametrization** X = ℘(D·F), Y = ℘′(D·F) (F the Eichler integral, D from B3) are Γ0(N)-invariant on H and satisfy Y² = 4X³ − g₂X − g₃ with the curve's rational g₂, g₃; dX/Y pulls back to D·2πi·f(z)dz. (Analytic map H → E(C) factoring through Γ0(N); algebraicity of X0(N) → E no | kernel-checked, standard axioms | [LC67a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) (`LC_modular_parametrization`) |
| **L^(r)(E,1) at every rank as an integral of the form** √N/(2π)·L^(r)(E,1) = M_r, M_j = ∫_{x>0}(log x)^j f(ix/√N)dx. Built on a general Mathlib-only theorem: every derivative of a Mellin transform (`iteratedDeriv_mellin_one`). | kernel-checked, standard axioms | [LCMellin1.lean](solve/strongbsd/fullbsd-20261221/record-20261226/LC/LCMellin1.lean) (`LCRoot.LC_L_leading_integral`) |
| **Long exact sequence of continuous Galois cohomology** For 0→A→B→C→0 of discrete G-modules (G any topological group): δ : C^G → H¹(G,A) and exactness of 0→A^G→B^G→C^G→H¹(A)→H¹(B)→H¹(C). | kernel-checked, standard axioms | [SEL1_delta_LES.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/selmer/SEL1_delta_LES.lean) |
| **Kummer map and the unconditional descent sequence** E(K)/nE(K) ↪ H¹(G_K,E[n]); for every elliptic curve over a char-0 field and n ≠ 0: 0 → E(K)/nE(K) → Sel^(n)(E/K) → Sha(E/K)[n] → 0, with divisibility of E(K̄) from TauCeti isogenies (private overlay port). Also restated over any field (I50). | kernel-checked, standard axioms | [SEL5_descent_unconditional.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/selmer/SEL5_descent_unconditional.lean) |
| **Mazur's control theorem over any Z_p-extension** Sel^{p^k}(E/K) → Sel^{p^k}(E/K_∞)^Γ has kernel ≤ p^{2k} (uniform in the layer) and cokernel ≤ #ker γ (local kernel). Inputs proved: inflation–restriction, #H¹(Γ,B) ≤ #B for procyclic Γ, H²(Γ,·) = 0, projectivity of Z_p (every Z_p-quotient of a profinite group  | kernel-checked, conditional on named hypotheses | [SEL11_control_cokernel.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/selmer/SEL11_control_cokernel.lean) (`ec_control_Zp_galois`) |
| **p-part of BSD from the Iwasawa main conjecture, end to end** From Mazur–Tate elements θ_n ∈ Λ = Z_p⟦T⟧ compatible mod ω_n with common trivial-character value c ≠ 0, *constructs* L_p ∈ Λ with L_p(0) = c (Λ complete); if Kato's and Skinner–Urban's divisibilities hold for that L_p, with Greenberg's condition, X torsion and | kernel-checked, conditional on named hypotheses | [I149_end_to_end.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I149_end_to_end.lean) |
| **Mazur's Euler-characteristic formula for f.g. torsion Λ-modules** For every f.g. Λ-module M killed by a ≠ 0 with T ∤ a: #coker(T) = #ker(T)·p^k. Proof by UFD induction on coprime factors: units, prime powers (primary_euler), coprime products (euler_split via CRT pseudo-isomorphisms); DVR length calculus. | kernel-checked, standard axioms | [I110b_mazur_euler.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I110b_mazur_euler.lean) |
| **Selmer-side Euler characteristic and both divisibility bounds** Pontryagin duality transfers Euler characteristics (#ker t = #coker t^∨); sel_euler: #Sel^Γ = #Sel_Γ·p^{v(char(0))}; Kato direction gives #Sel^Γ ≤ #Sel_Γ·p^{v_p L(0)}, SU direction the reverse; both ⇒ equality exactly. Greenberg's no-finite-submodule condition | kernel-checked, conditional on named hypotheses | [I122_sel_euler.lean](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I122_sel_euler.lean) |
| **The curve's own p-adic L-function data** For every C/Q and p ∤ N: the Mazur–Tate elements of its p-adic MSD distribution are compatible in lim V[Z/p^n] (values in Q_p ⊗ R); one c > 0 with c·Re cuspSym(q)f ∈ ZΩ₀+ZΩ₁ for every rational q (boundedness ⇒ a bounded measure at ordinary p); T_p relation on  | kernel-checked, standard axioms | [C16L11_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/record-20261226/C16L11_fullBSD_Q.lean) |
| **The FormalConjectures modularity statement is false as written** For EVERY E/Q, ¬ModularityConjecture.modularityConjecture E: FC reads a_n off the q_N = e^{2πiτ/N} expansion; a 1-periodic cusp form has q_N-coefficients only at multiples of N, so a₁ = 0, contradicting a₁ = 1 of a normalized eigenform (level N ≥ 2); level 1 b | kernel-checked, standard axioms | [FullProofS105.lean](solve/gapiso/whole/FullProofS105.lean) |
| **Two-input universal reduction `Rat_weakBSD_of_modularity1_rank`** For every elliptic E/Q, FormalConjectures' (FC) frozen WeakBSD E follows from (i) correctly normalised modularity (period-1 normalised eigenform with a_p(f)=a_p(E) off N) and (ii) the rank equality. Proved inside the file, with no sorry: Euler product, local f | kernel-checked, conditional on named hypotheses | [FullProofS105.lean](solve/gapiso/whole/FullProofS105.lean) |
| **Universal frozen proof reduced to modularity + Gross-Zagier-Kolyvagin (FullProofS115)** A whole proof of FC Rat.weakBSD in which the kernel names every remaining hole. Those holes are modularity (N, f, hf, hap), kolyvagin0 (L(E,1)=0 needs a point of infinite order), kolyvagin (L'(E,1)≠0 gives rank ≤1), heegner / heegner_infinite, and `neg` (order | kernel-checked reduction with named holes | [FullProofS115.lean](solve/gapiso/whole/FullProofS115.lean) |
| **E5 (y²=x³−25x) weak BSD, the program's first positive-rank close (30 November – 1 December 2026)** Rank exactly 1 (point (−4,6), 2-adic doubling chain, 2-descent ≤8). An ε=−1 theta-kernel FE mod 20 from 400 Gauss-sum certificates. a_n(E5) = χ5(n)a_n(32a). A T_5 log-moment certificate (head ≥0.62, tail ≤0.45). 14,107 lines; two independent compositions. | kernel-checked, standard axioms | [E5_weakBSD_CLEAN.lean](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) |
| **Six rank-one closes E5, E13, E29, E37, E53, E61 (every prime n≡5 mod 8 below 65)** E8 + per-n head certificate + generated descent + a point (2-cover search; PARI ellheegner for 53, 61) + nontorsion criterion. | kernel-checked, standard axioms | [e13close.lean](oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/arena/solve/e13close/e13close.lean) |
| **f32 is weight-2 modular on all of Γ0(32) (`f32_Gamma0_32`)** g2 = η(z)²η(2z)² is weight 2 on Γ0(2) with character i^(a(b−h)), by Euclid descent on T and [[1,0],[2,1]] (Fricke + quarter shift). f32(z)=g2(4z), and the exponent vanishes mod 4 on Γ0(32). Supporting steps: f32¹² = Δ(4z)Δ(8z) is weight 24 on Γ0(8), the multip | kernel-checked, standard axioms | [F32Zeta1.lean](oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/claude-solve/F32Zeta1.lean) |
| **Farey boundary certificate on the 48 vertices of Γ0(32)** For χ_p, the χ-twisted sum Σ_a χ(a)(B(a/p) − B∞) vanishes for ANY B obeying the cusp period law. The proof is an exact integer combination of the 96 S/U relations (matrix rank 39, max coefficient 20), checked by `decide` / `decide +kernel`. CLEAN for N = 41, 1 | kernel-checked, standard axioms | [E41Chi41Farey.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/E41Chi41Farey.lean) |
| **Weak BSD at analytic rank 2: E41, E137, E257, E313, E353** Each final theorem proves the central zero from the χ_p Farey sum, L'(1)=0 from the symmetric FE, L''(1)≠0 from the log-squared certificate, and rank 2 by descent, against FC's literal WeakBSD. | kernel-checked, standard axioms | [E41Final6.lean](oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/arena/solve/c41/E41Final6.lean) |
| **Certificate ⇔ L(E_n,1)=0 on 403/403 odd squarefree n<1000** A Kronecker-character Farey certificate on the 48 Γ0(32) vertices exists for 239 n and is obstructed for 164. The certified n are 205 rank 1 + 34 rank 2, and all obstructed n are rank 0. PARI agrees in 403/403. Primes p≡1 mod 8 below 1000: 37/37 (7 rank 2, 30  | measured (exact computation) | [sweepK.log](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweepK.log) |
| **The rank-0 Farey obstruction equals Tunnell's integer (62/62)** For all 62 rank-0 odd squarefree n<400, the obstruction coefficient c(n) = ±(A−2B)²/16 exactly, with A = #{x²+2y²+8z²=n} and B = #{x²+2y²+32z²=n}. In every certificate case A=2B. | measured (exact computation) | [tunnell400.log](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/tunnell400.log) |
| **E34 weak BSD (`E34Cert.actual_E34_weakBSD`)** Analytic rank = algebraic rank = 2 for y²=x³−1156x. This is the sixth rank-two close and the only one with n≡2 mod 4 and composite n. | kernel-checked (package replay), standard axioms | [E34FullClose.lean](evidence/bsd-e34-full-close-20261203/E34FullClose.lean) |

## What the Lean kernel has checked

Every row links to a Lean file with its kernel log beside it. "Standard axioms" means the kernel's own report reads `[propext, Classical.choice, Quot.sound]` and nothing else.

### For every elliptic curve over $\mathbb Q$

| Result | Kernel verdict | Open it |
|---|---|---|
| **The strong conjecture is equivalent to the arithmetic of one rational number.** Strong BSD for $E$ holds if and only if $L^{(r)}(E,1)/r! = t\,\Omega_E\,\mathrm{Reg}(E)$ for a rational $t$ that has the BSD ratio's $p$-adic valuation at the finitely many primes dividing $t$ or the ratio. | Three theorems, no hypotheses, standard axioms | [The equivalence](#strong-bsd-over-q-is-equivalent-to-its-arithmetic-core) · [file and log](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/README.md) |
| **The whole conjecture follows from four named statements.** Three are in the literature: the periods of the newform against the real period (Eichler–Shimura, Manin), rationality at rank 1 (Gross–Zagier), and the $p$-part (proved for many primes: Kato, Skinner–Urban and later work). The fourth, rationality at rank $\ge2$, has no proof anywhere. At ranks 0 and 1 only the first three are used. The first of the four is now proved here for every curve (`LC_rank0_value_den_all`, LC67a). | 0 errors; the four statements are its only hypotheses | [The whole theorem](#strong-bsd-over-q-the-whole-theorem) · [COND53a](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND53a_fullBSD_Q.lean) |
| **The whole conjecture in one proof with one kernel error, and that error is the order of Sha.** In [LC67a](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) (10,087 lines, no `sorry` in the source) the kernel's single open goal is $\lvert\text{Ш}(E)\rvert=\dfrac{L^{(r)}(E,1)\,\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}{r!\,\Omega_E\,\mathrm{Reg}(E)\prod_p c_p}$, for every rank. The rank-0 lattice comparison is proved inside the file, and it took the whole proof from 7 kernel errors to 1. | 1 kernel error, 1 goal | [LC67a](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) · [log](solve/strongbsd/fullbsd-20261221/record-20261226/logs/LC67a_fullBSD_Q.log) · [the LC line](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/615217b5-lattice-comparison.md) |
| **$`L(E,1)/\Omega_E`$ is rational for every elliptic curve over $\mathbb Q$** (`LC_rank0_value_den_all`), from the lattice comparison in both signs. One integer $D$ puts $`D\cdot\{\gamma\}_f`$ in the curve's own period lattice for every $`\gamma\in\Gamma_0(N)`$ (`LC_modular_lattice_commensurable`). Every $`\Gamma_0(N)`$ loop symbol has real part in $`\mathbb Q\cdot\Omega_E`$ (`LC_period_statement`). Those real parts are integer multiples of one attained number (`LC_symbol_real_generator`). | Inside LC67a, standard axioms | [the LC line](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/615217b5-lattice-comparison.md) |
| **The modular parametrization, from the newform.** $X=\wp(D F)$ and $Y=\wp'(D F)$ are $`\Gamma_0(N)`$-invariant and satisfy $`Y^2=4X^3-g_2X-g_3`$ with the curve's rational $`g_2,g_3`$; $dX/Y$ pulls back to $D\cdot2\pi i\,f(z)\,dz$ (`LC_modular_parametrization`, `LC_modular_parametrization_differential`). Every cusp maps to a torsion point of $\mathbb C/L$: $`(a_p-(p+1))\,D\cdot\{q\}_f`$ lies in the lattice for every rational cusp $q$ and every prime $p\equiv1\pmod N$ (`LC_manin_drinfeld`). | Inside LC67a, standard axioms | [the LC line](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/615217b5-lattice-comparison.md) |
| **The analytic half of the formula, written with no $L$-function in it.** The sign of the functional equation is $(-1)^{\mathrm{rank}}$ (`LC_root_number_parity`, for any completed $L$-function; `LC_parity_of_rank` packages it with the completion for every curve; both in LC67a). $`L(E,1)=(1+(-1)^r)\sum_d \frac{a_d}{d}e^{-2\pi d/\sqrt N}`$ (`LC_L1_series_rank`). At every rank, $`\frac{\sqrt N}{2\pi}L^{(r)}(E,1)=M_r=\int_0^\infty(\log x)^r f(ix/\sqrt N)\,dx`$ (`LC_L_leading_integral`). The rank is the first $n$ with $`M_n\ne0`$ (`LC_rank_eq_first_moment`). | Inside LC67a, standard axioms | [the LC line](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/615217b5-lattice-comparison.md) |
| **The rank-0 period comparison, built a second, independent way.** Through the real locus of $\wp$, with one-root and three-root branches: $`\mathrm{Re}\{S\}_f/\Omega_E\in\mathbb Q`$ for every curve (`S_symbol_rational`). | Inside SOLVE7_36 (3 kernel errors), standard axioms | [SOLVE7_36](solve/strongbsd/fullbsd-20261221/record-20261226/SOLVE7_36_fullBSD_Q.lean) · [the SOLVE7 line](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/51cd1dee-solve7-period-comparison.md) |
| **The whole proof as four named statements, with rank-0 rationality proved.** Rank-1 rationality comes from the Gross–Zagier–Kolyvagin twist identity. The whole $p$-part rests on two statements: the $\ell$-part at good primes, and the valuation identity at the primes dividing $\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert\prod c_p$. | 4 kernel errors, each a named statement | [OM216a](solve/strongbsd/fullbsd-20261221/record-20261226/OM216a_fullBSD_Q.lean) · [the obligation graph](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/a882bdba-obligation-graph.md) |
| **The whole conjecture in one proof with one kernel error, and that error is one equation: the formula, for every rank.** $L^{(r)}(E,1)/r!=\frac{\lvert\text{Ш}\rvert\prod_p c_p}{\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}\,\Omega_E\,\mathrm{Reg}(E)$ is the only goal the kernel leaves open. Analytic continuation, order of vanishing equal to the Mordell–Weil rank, finiteness of Sha and every local fact are proved inside the file, and the rank-0 value, the period comparison and the $p$-part at the bad primes are derived from that one equation. | 1 kernel error, 1 named goal; 8,861 lines, no `sorry` in the source | [OM183n](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/OM183n_fullBSD_Q.lean) · [the live frontier](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/README.md) · [how the proof is built](#how-the-proof-is-built) |
| **The real period of the curve is a period of its own lattice.** The curve's lattice has rational invariants, the torus coordinate solves the curve's period equation, the period integral over the unbounded tail is half the smallest real period, and the bounded oval has the same integral as the tail. | 27 theorems, standard axioms, 0 errors | [The period lattice](solve/strongbsd/fullbsd-20261221/lemmas/period-lattice/README.md) |
| **$L(E,1)$ is the modular symbol of the curve's newform:** $`L(E,1)=\{0,i\infty\}_f`$, with Hecke's integral $`L(E,1)=\dfrac{2\pi}{\sqrt N}\displaystyle\int_0^\infty f\!\left(\tfrac{ix}{\sqrt N}\right)dx`$. | Standard axioms | [The period link](#the-period-link-for-every-elliptic-curve-over-q) |
| **The Manin identity at the cusps and Manin–Drinfeld integrality:** $`(p+1-a_p)\,\{0,i\infty\}_f=-\sum_{1\le j<p}\{\delta_j\}_f`$ with every $`\delta_j\in\Gamma_0(N)`$, for the newform of every $E/\mathbb Q$ and every prime $p\nmid N$. | Standard axioms | [ALC1w](#the-kernel-record-alc1h) |
| **The $p$-part of the formula follows from the Iwasawa main conjecture, in one kernel-checked proof.** From the Mazur–Tate elements of the curve, the kernel builds the $p$-adic $L$-function $`L_p\in\mathbb Z_p[[T]]`$ with $`L_p(0)=c`$, and proves that Kato's and Skinner–Urban's divisibilities for it, with Greenberg's condition, give $`v_p\lvert\text{Ш}[p^\infty]\rvert+v_p(\lvert \mathrm{coker}\rvert )=v_p(c)+v_p(\lvert \ker\rvert )`$ for the control map. Along the way: $`\mathbb Z_p[[T]]`$ is $(p,T)$-adically complete, complete Nakayama, the Selmer dual is finitely generated, Mazur's Euler-characteristic formula, both divisibility directions, $`\lvert \text{Sel}^\Gamma\rvert =\lvert \text{Sel}_\Gamma\rvert \cdot p^{v(L(0))}`$ exactly, both $p$-part Sha inequalities, and the prime-by-prime assembly into real inequalities. | 246 theorems on standard axioms in 143 files; the end-to-end file has 177 declarations, 0 errors | [The $p$-part machine](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md) · [I149](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I149_end_to_end.lean) |
| **The $p$-adic $L$-function of the curve at the trivial character.** For the curve's own modular symbol, the Mazur–Tate–Teitelbaum measure is a distribution, and every Mazur–Tate element has trivial-character value $`(1-1/\alpha)^2\,\{0,i\infty\}_f`$, the same modular symbol as in the frozen formula. The $`T_p`$ relation on cusp symbols is proved at every prime. | Standard axioms | [I150b](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/iwasawa/I150b_curve_mtt.lean) · [I146–I148](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md) |
| **The descent sequence and Mazur's control theorem.** $0\to E(K)/nE(K)\to\text{Sel}^{(n)}(E/K)\to\text{Ш}(E/K)[n]\to0$ with no hypothesis, over any field of characteristic 0. Over any $`\mathbb Z_p`$-extension, the control map has $\lvert \ker\rvert \le p^{2k}$ and $\lvert \mathrm{coker}\rvert \le\lvert \ker\gamma\rvert$, with $`H^2(\Gamma_n,\cdot)=0`$ and the splitting $`G_K=N\rtimes\mathbb Z_p`$ proved. | 71 theorems on standard axioms in 14 files | [The Selmer side](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md#the-selmer-side-session-54ad0256) |
| **Heights and the regulator.** The canonical height obeys the parallelogram law, and a point of height zero is a torsion point. The Néron–Tate pairing is symmetric and additive. The regulator is nonzero. For any $r$ independent points, $\det\mathrm{Gram}(P_1,\dots,P_r)=n^2\,\mathrm{Reg}(E)$ with $n>0$, at every rank. | Standard axioms: 62 declarations, 0 errors | [Tower](solve/strongbsd/tower/Tower.lean) · [log](solve/strongbsd/tower/Tower.log) · [OM5:586–857](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L586) |
| **The points over every $p$-adic field.** $E(\mathbb Q_p)$ is compact and Hausdorff, translation by a point is continuous, and the points with nonsingular reduction form an open subgroup. So **every Tamagawa number is finite, at every prime.** | Kernel-accepted inside the whole proof with zero errors; the topology lane on standard axioms | [OM5:2358–3488](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2358) · [topology lane](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.lean) |
| **The leading coefficient is a positive real number, and it is the classical derivative $L^{(r)}(E,1)/r!$.** The real period is positive. The $L$-function is multiplicative with $\lvert a_n\rvert\le n^2$. | Standard axioms | [The formula in classical form](#the-leading-term-formula-in-classical-form) |
| **OpenAI's modularity theorem compiles inside the frozen theorem**, and with it strong BSD over $\mathbb Q$ is six named classical statements. The file checks in 52 seconds. | Standard axioms on the modularity theorem; the six statements are the only open goals | [ALC1h](#the-kernel-record-alc1h) |

### For specific curves

| Result | Kernel verdict | Open it |
|---|---|---|
| **21 unconditional weak-BSD theorems, six of them at analytic rank two.** For $y^2=x^3-n^2x$ with $n=34, 41, 137, 257, 313, 353$, the kernel proves $L(E,1)=0$, $L'(E,1)=0$ and $L''(E,1)\ne0$ from exact certificates, and proves the rank is exactly two. The theorems of Gross–Zagier and Kolyvagin stop at rank one, so each of these proofs carries its own certificate. The rank-two theorems are dated 2 and 3 December 2026, seventeen days before OpenAI's general weak-BSD proof of 19 December. | Standard axioms on every final theorem; no `native_decide` | [Rank two](#analytic-rank-two) · [How $E_{34}$ closes](#how-e34-closes) · [all 21 receipts](docs/CURVE_RECEIPTS.md) |
| **The formula itself, measured at rank two and rank three.** On $`E_{34}`$ (rank 2) the analytic order of Sha is 1 to 59 digits. On 5077a1 (rank 3), $L'''(E,1)/3!=\Omega\cdot\mathrm{Reg}$ to every printed digit, and the same ratio is 1 on five quadratic twists. The $p$-adic regulator of $`E_{34}`$ is nonzero at all ten good ordinary primes from 5 to 97. | PARI/GP at 60-digit precision; the $`E_{34}`$ run reproduces byte for byte | [$`E_{34}`$](#e34-the-rank-two-wall-measured) · [5077a1](#5077a1-the-rank-three-wall-measured) · [$p$-adic](#e34-p-adic-regulators-and-point-counts) |
| **Weak BSD at any rank from a descent bound.** `weakBSD_rank_of_descent`: for any $E/\mathbb Q$ and any $r$, analytic order $r$, rank at least $r$, full rational 2-torsion and a 2-descent quotient of size at most $4\cdot2^r$ give weak BSD. | Standard axioms | [General theorems](#general-theorems) |
| **A defect in a public benchmark statement.** `fc_modularity_false`: the `modularityConjecture` statement in the pinned FormalConjectures commit, as formalized, is false for every elliptic curve over $\mathbb Q$. The corrected form is the one this program uses. | Standard axioms | [General theorems](#general-theorems) |

Searches of the public record (Mathlib, Lean, Isabelle and Rocq projects, arXiv) found no earlier machine-checked proof of any of the following.
- **Searched 23 December 2026:** the equivalence of strong BSD with its arithmetic core, the reduction of strong BSD to named statements, $L(E,1)$ as a modular symbol, Hecke's integral for $L(E,1)$, Manin–Drinfeld integrality, the canonical height with the regulator and the Gram index, compactness of $E(\mathbb Q_p)$, and finiteness of Tamagawa numbers.
- **Searched 26 December 2026:**
  - $L(E,1)/\Omega_E\in\mathbb Q$ for every elliptic curve over $\mathbb Q$;
  - the $p$-adic $L$-function of an elliptic curve built from its Mazur–Tate elements. The only earlier Lean $p$-adic $L$-function is Kubota–Leopoldt's, in Lean 3; Banwait, arXiv 2609.08431, notes that Mathlib has none;
  - Mazur's control theorem;
  - the descent sequence for Sha;
  - the deduction of the $p$-part from the main conjecture.

The Manin identity is proved here at every prime $p\nmid N$ (ALC1w, 22 December). OpenAI's library has Manin's trick only at primes $p\equiv1\pmod N$ (`Modular.Transport.manin`, 19 December), so the identity here is more general and was proved independently.

### What is left: the formula itself

**The whole frozen theorem has one kernel error, and it is the order of Sha.** In [LC67a](solve/strongbsd/fullbsd-20261221/record-20261226/LC67a_fullBSD_Q.lean) (10,087 lines) the kernel's single open goal, verbatim from [its log](solve/strongbsd/fullbsd-20261221/record-20261226/logs/LC67a_fullBSD_Q.log), is

```
⊢ ↑(Nat.card ↥E.tateShafarevich) =
    (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re * ↑(Nat.card ↥(AddCommGroup.torsion E.Point)) ^ 2 /
      (↑(Module.finrank ℤ E.Point).factorial * (period E * Affine.Point.regulator E) *
        ↑(toProjective E).tamagawaProduct)
```

The same distance, reached on the earlier main line: in [OM183n](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/OM183n_fullBSD_Q.lean) (24 December 2026, 8,861 lines, no `sorry` in the source) the kernel's single open goal is

$$\frac{L^{(r)}(E,1)}{r!}=\frac{\lvert\text{Ш}(E)\rvert\,\prod_p c_p}{\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}\;\Omega_E\;\mathrm{Reg}(E),\qquad r=\mathrm{rank}E(\mathbb Q),$$

for every rank at once. Everything else in the frozen theorem is accepted by the kernel inside that file.

**Inside the equation.** [OM183t](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/OM183t_fullBSD_Q.lean) proves the formula from three named goals, each smaller than the formula:

| Open goal | What it says |
|---|---|
| The period comparison | Some loop $`\delta\in\Gamma_0(N)`$ has $`\Omega_E=q\cdot\mathrm{Re}\,\{\delta\}_f`$ with $q\in\mathbb Q$. Proved since for every curve (`LC_period_statement`, LC67a) |
| Rationality at positive rank | $L^{(r)}(E,1)/r!=t\,\Omega_E\,\mathrm{Reg}(E)$ for some rational $t$ |
| The $p$-part | That rational has the BSD ratio's valuation at a prime $p$. The deduction from the Iwasawa main conjecture is kernel-checked: [the $p$-part machine](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md) |

The curve half of the period comparison is proved: [27 theorems on the standard axioms](solve/strongbsd/fullbsd-20261221/lemmas/period-lattice/README.md) carry the curve's real period integral onto its own lattice. The full record of both steps is [the live frontier](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/README.md).

**The same distance, cut along the literature.** A second whole proof owes exactly four statements, and the kernel wrote each one out as a standalone Lean theorem:

| Statement | In the literature |
|---|---|
| A $\Gamma_0(N)$ modular symbol of the newform is a rational multiple of the curve's real-period integral | Published (Manin–Drinfeld, Eichler–Shimura); proved here for every curve (`LC_period_statement`, LC67a) |
| The rank-1 twist identity that makes the BSD ratio rational | Published (Gross–Zagier, Kolyvagin) |
| The rational $t$ has the BSD ratio's valuation at the finitely many primes that matter | Proved for many primes (Kato, Skinner–Urban and later work). The step from their divisibilities to this valuation is kernel-checked here: [the $p$-part machine](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md) |
| At rank $\ge2$, $L^{(r)}(E,1)/r!\in\mathbb Q\,\Omega_E\,\mathrm{Reg}(E)$ | Open. The [frontier campaigns](#the-frontier-campaigns) attack it and the $p$-part, with 85 kernel-checked pieces so far |

### Check it yourself

Each strong-BSD proof is one standalone Lean file. [REPLAY.md](REPLAY.md) gives the pinned workspace (Lean `v4.34.1`, Mathlib `d13f23b7`, openai/math `25d68c07`) and the command:

```sh
lake env lean solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean
```

The kernel prints the standard axioms for `fullBSD_iff_formula`, `fullBSD_iff_core` and `fullBSD_iff_core_bad`.

### What it stands on

The strong-BSD proof imports OpenAI's kernel-checked library [openai/math](https://github.com/openai/math), released 19 December 2026: weak BSD over $\mathbb Q$, finiteness of Sha, and the modularity theorem for every elliptic curve over $\mathbb Q$. The statement is FormalConjectures' (Google DeepMind), after Dokchitser and Dokchitser, *Annals of Math.* 172 (2010). Mathlib and TauCeti supply the foundations. Everything in the tables above is proved in this repository on top of them. The 21 curve theorems are separate: they were proved one curve at a time before that release, and they do not use it. Full credits are [below](#credits-and-provenance).

### How it was built

Jared Wilder's **Frontier Formalizer** reads a classical proof written in LaTeX and returns Lean statements bound to it. Deterministic tools do the reduction, and a model is left with between 1.7% and 3.6% of the input. On this problem it wrote the six classical statements with bridges into the proof, and it found that the proof's own twist hypothesis could be met by any function at all and replaced it with the true $L$-function of a quadratic twist. It cut the check of a whole proof from a 9,863-module build to the 1,416 modules the proof needs, which is why one whole proof checks in under a minute. This repository holds 1,660 whole-proof files of the frozen theorem (counted on 26 December), 232 of them the Formalizer's FF series. [The six statements](#the-six-statements-formalized-by-the-frontier-formalizer) · [The one-call shooter](#the-frontier-formalizer-as-a-one-call-shooter)

## The whole record, session by session

Five sessions worked the frozen theorem from 21 to 26 December 2026. Each wrote a deep record of its wins, with every theorem, file, ledger key and Backblaze location. All five records and every file they cite are in [record-20261226](solve/strongbsd/fullbsd-20261221/record-20261226/README.md).

| Line | Session | What it proved | Record |
|---|---|---|---|
| The lattice comparison | 615217b5 | From 7 kernel errors to 1, with the rank-0 lattice block; then 24 volleys of theorems for every curve over $\mathbb Q$ | [615217b5-lattice-comparison.md](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/615217b5-lattice-comparison.md) |
| The period comparison | 51cd1dee | The curve half and the form half of $`\mathrm{Re}\{S\}_f/\Omega\in\mathbb Q`$ | [51cd1dee-solve7-period-comparison.md](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/51cd1dee-solve7-period-comparison.md) |
| Galois cohomology | 54ad0256 | The δ map, the unconditional descent sequence, base change, and Mazur's control theorem over any $\mathbb Z_p$-extension | [54ad0256-galois-cohomology.md](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/54ad0256-galois-cohomology.md) |
| The obligation graph | a882bdba | The whole proof down to four named statements, each checked against refutation | [a882bdba-obligation-graph.md](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/a882bdba-obligation-graph.md) |
| The vault and the $p$-part machine | c16e2f73 | The Iwasawa line I1–I150b and this repository's PRs #28–#49 | [c16e2f73-vault.md](solve/strongbsd/fullbsd-20261221/record-20261226/WIN-DOCS/c16e2f73-vault.md) |

## Contents

- **Strong BSD over $\mathbb Q$:** [The equivalence](#strong-bsd-over-q-is-equivalent-to-its-arithmetic-core) · [The whole theorem](#strong-bsd-over-q-the-whole-theorem) · [How it is built](#how-the-proof-is-built) · [How it came down](#how-the-whole-theorem-came-down) · [The last statement](#the-last-statement-the-bsd-formula) · [Reduced to its open core](#the-alchemy-strong-bsd-over-q-reduced-to-its-open-core) · [The six statements, formalized](#the-six-statements-formalized-by-the-frontier-formalizer) · [The kernel record](#the-kernel-record-alc1h) · [The period link](#the-period-link-for-every-elliptic-curve-over-q) · [The one-call shooter](#the-frontier-formalizer-as-a-one-call-shooter) · [Modularity and twists](#the-rationality-half-modularity-and-twists-inside-the-whole-proof) · [Theorem table](#theorem-table) · [The formula in classical form](#the-leading-term-formula-in-classical-form)
- **The whole record:** [Session by session](#the-whole-record-session-by-session) · [record-20261226](solve/strongbsd/fullbsd-20261221/record-20261226/README.md)
- **The frontier:** [Campaigns](#the-frontier-campaigns) · [$`E_{34}`$ measured](#e34-the-rank-two-wall-measured) · [5077a1 measured](#5077a1-the-rank-three-wall-measured) · [$`E_{34}`$ $p$-adic](#e34-p-adic-regulators-and-point-counts) · [Obligation graph](#the-obligation-graph) · [The $p$-part machine](solve/strongbsd/fullbsd-20261221/lemmas/p-part-machine/README.md) · [Live frontier](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/README.md)
- **Weak BSD, curve by curve:** [All 21 curves](#curve-specific-weak-bsd) · [Rank two](#analytic-rank-two) · [How $E_{34}$ closes](#how-e34-closes) · [General theorems](#general-theorems) · [Exact certificates](#exact-analytic-certificates)
- **The library:** [Mathematical library](#mathematical-library) · [Research packages](#research-packages)
- **Checking and credit:** [Replay](REPLAY.md) · [Reproducibility](#proofs-and-reproducibility) · [Credits](#credits-and-provenance) · [How to cite](#how-to-cite)

## Strong BSD over Q is equivalent to its arithmetic core

**For every elliptic curve $E$ over $\mathbb Q$, the Lean kernel proves, with no hypotheses and on the standard axioms alone, that the full strong BSD conjecture for $E$ is equivalent to a statement about one rational number.**

```lean
theorem fullBSD_iff_core_bad (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E ↔ (∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → ∃ t : ℚ,
      (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) =
        (t : ℝ) * E.period * Affine.Point.regulator E ∧
      ∀ p : ℕ, p.Prime → p ∣ t.num.natAbs * t.den * q.num.natAbs * q.den →
        padicValRat p t = padicValRat p q)
  -- q = |Sha(E)| * prod_p c_p / |E(Q)_tors|^2, written out in full in the file
```

Three theorems make the chain, each reporting `depends on axioms: [propext, Classical.choice, Quot.sound]` in the [kernel log](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.log):

| Theorem | Strong BSD for $E$ holds exactly when |
|---|---|
| [`fullBSD_iff_formula`](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean#L5273) | the leading-term formula $L^{(r)}(E,1)/r! = \frac{\lvert\text{Ш}\rvert\prod_p c_p}{\lvert E(\mathbb Q)_{\rm tors}\rvert^2}\,\Omega_E\,\mathrm{Reg}(E)$ holds |
| [`fullBSD_iff_core`](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean#L6064) | $L^{(r)}(E,1)/r! = t\,\Omega_E\,\mathrm{Reg}(E)$ with $t\in\mathbb Q$ having the BSD ratio's valuation at every prime |
| [`fullBSD_iff_core_bad`](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/S5_IFF6a_fullBSD_Q.lean#L6078) | the same, checked only at the finitely many primes dividing $t$ or the ratio |

So analytic continuation, the order of vanishing, finiteness of Sha and the step from the trailing coefficient to the $r$-th derivative are theorems, standing on OpenAI's kernel-checked weak BSD. What strong BSD over $\mathbb Q$ asks beyond them is exactly two things: that the leading coefficient over $\Omega_E\,\mathrm{Reg}(E)$ is rational, and that the rational has the predicted valuation at finitely many primes. Full statements, the three files and their hashes: [the equivalence folder](solve/strongbsd/fullbsd-20261221/whole-proof/equivalence/README.md).

## Strong BSD over Q: the whole theorem

**From four named statements, the Lean kernel derives the full Birch and Swinnerton-Dyer formula for every elliptic curve over $\mathbb Q$: rationality of the BSD ratio at each rank, plus the $p$-part of the formula, and nothing else.**

That is [`COND55a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND55a_fullBSD_Q.lean). It has 0 errors, exactly four `sorry`s, and the axioms `[propext, sorryAx, Classical.choice, Quot.sound]`. Its four hypotheses:

| Hypothesis | Status |
|---|---|
| rank 0: $L(E,1)/\Omega_E\in\mathbb Q$ | proved here since: `LC_rank0_value_den_all` (LC67a), standard axioms, every curve |
| rank 1: the BSD ratio is rational | published (Gross–Zagier) |
| rank $\ge2$: the BSD ratio is rational | no proof in any source checked |
| the $p$-part, for every prime | proved for many primes |

In [`COND60a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND60a_fullBSD_Q.lean), which is CLEAN with the same four hypotheses, the theorem's assembly is two kernel-stated lemmas, carved by the Frontier Formalizer:
- `carve_1`: the rank-0 formula;
- `carve_2`: the formula at every rank $\ge1$.

`fullBSD_Q` itself just chooses between them by rank.

The version below rests on more basic inputs, and its kernel-checked derivation gives the rank-0 rationality from the period statement.

The proof is [`COND53a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND53a_fullBSD_Q.lean), with its kernel log beside it. The kernel reports 0 errors and exactly four `sorry` warnings, one at each hypothesis, and `#print axioms FullBSDQ.fullBSD_Q` gives `[propext, sorryAx, Classical.choice, Quot.sound]`.

| # | Hypothesis | Status |
|---|---|---|
| 1 | one finite generating set of $`\Gamma_0(N)`$ has real periods in $`\mathbb Q\,\Omega_E`$ | published (Eichler–Shimura, modular parametrization); proved here since for every curve (`LC_period_statement`, LC67a) |
| 2 | the $p$-part of the formula, for every prime $p$ | proved for many primes (Kato, Skinner–Urban, later work) |
| 3 | at rank 1, the BSD ratio is rational | published (Gross–Zagier) |
| 4 | at rank $\ge 2$, the BSD ratio is rational | no proof in any source checked |

The file proves the rest itself:
- weak BSD and finiteness of Sha, taken from OpenAI's kernel-checked library;
- the closure induction that carries hypothesis 1 from the generators to every loop;
- the Manin constant and rank-0 rationality;
- the $p$-adic assembly of the formula.

At ranks 0 and 1, only hypotheses 1, 2 and 3 are used. The full record, with all four statements quoted exactly as the kernel checked them, is [STRONG-BSD-CONDITIONAL-CERTIFICATE.md](solve/strongbsd/fullbsd-20261221/STRONG-BSD-CONDITIONAL-CERTIFICATE.md).

The target is the full conjecture, for every elliptic curve over $\mathbb Q$, with nothing weakened:

```lean
noncomputable def bsdQuotient [E.IsElliptic] [Module.Finite ℤ E.Point] : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E
```

That is analytic continuation, order of vanishing equal to the Mordell–Weil rank, finiteness of Sha, and the exact leading coefficient

$$
\lim_{s\to1}\frac{L(E,s)}{(s-1)^r}
=\frac{\Omega_E\,\mathrm{Reg}(E)\,\lvert\text{Ш}(E)\rvert\,\prod_p c_p}
{\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2}.
$$

The period, regulator, Tamagawa product and BSD quotient are FormalConjectures' own definitions (commit `3858303e`, `FormalConjectures/Millennium/BSD.lean`), after Dokchitser and Dokchitser, *Annals of Math.* 172 (2010), Conjecture 2.1. The statement was frozen before the first shot ([frozen statement](solve/strongbsd/fullbsd-20261221/Frozen_fullBSD_Q.lean), [question lock](solve/strongbsd/fullbsd-20261221/QUESTION-LOCK.json)) and frozen again, character for character, for the 12-22 run ([second freeze](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/Frozen_fullBSD_Q_solve2.lean)). Every lead proof file (T41a, T46a, RS19b, RS55a, OM5, OM8, OM9, OM9b, OM10, OM13c, OM19a, OM23d, OM25e and OM25f) carries the same statement: its definitions and statement block hash to `5253e404f8a29b90` once comments, whitespace and the heartbeat option are normalized, exactly as the frozen file does.

**The proof file.** [`OM5_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean) proves `FullBSDQ.fullBSD_Q` in one 4,242-line file (main theorem at [line 3717](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3717)). Its kernel [log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log) reports exactly **one** error, an unsolved goal at [line 3886](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3886). That goal is the BSD formula, and every case it lists is a hole the proof names. The file contains no `sorry`, `admit`, `native_decide` or added axiom. Above the main theorem, 147 supporting theorems and lemmas compile in the same file with zero errors. The axiom report of the whole theorem is `[propext, sorryAx, Classical.choice, Quot.sound]` (log line 1261), and `sorryAx` enters only through the named formula statements.

### How the proof is built

| Conjunct | How it closes in `fullBSD_Q` |
|---|---|
| ① Analytic continuation | `L` is OpenAI's entire Hasse–Weil $L$-function, from `OAI.NumberTheory.BSD.RADCOM.main` ([OM5:3848](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3848)). |
| ② Order equals rank | The same call returns OpenAI's weak BSD over $\mathbb Q$ (`Rat.weakBSD`, Lean, 2026-12-19). |
| ③ Sha is finite | `WeierstrassCurve.Affine.Rat.finite_tateShafarevich` ([OM5:3866](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3866)). Mordell–Weil comes from TauCeti's `fg_point_of_numberField`. |
| ④ Leading coefficient | Write $c$ for the trailing coefficient of $L$ at $1$ and $q=\lvert\text{Ш}\rvert\prod c_p/\lvert E_{\mathrm{tors}}\rvert^2$. The proof rewrites $c$ as $L^{(r)}(1)/r!$, proves that number is real, and reduces $c=q\cdot\Omega\cdot\mathrm{Reg}$ to the real identity $\mathrm{Re}\,L^{(r)}(1)/r!=q\cdot\Omega\cdot\mathrm{Reg}$ ([OM5:3883–3886](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3883)). It then splits on the rank and checks that $q\cdot\Omega\cdot\mathrm{Reg}$ is the BSD quotient. The Tamagawa product is nonzero because every local component group is finite, and that finiteness is proved in the file at every prime. |

Inside ④ the kernel has accepted every input except the formula itself:

- **The leading coefficient is a positive real number, for every curve.** $L$ has no zero with $\mathrm{Re}\,s>1$, by OpenAI's `RankCircuits.HW.Radial.nonzero`. It is real on $(1,\infty)$, by the reflection $M(s)=\overline{L(\bar s)}$ and the identity theorem. It tends to $1$ as $\sigma\to\infty$, so it is positive on the whole half-line by the intermediate value theorem. The trailing coefficient is the limit of $L(\sigma)/(\sigma-1)^r$, so it is real, nonnegative and nonzero.
- **The limit is the classical derivative.** For entire $L$ with a zero of order $r$ at $1$, the trailing coefficient is $L^{(r)}(1)/r!$ (`trailing_eq_iteratedDeriv`, [OM5:3513](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3513)). The BSD limit equals $c$ exactly when $L^{(r)}(1)/r!=c$ (`bsd_limit_iff_derivative`, [OM5:3577](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3577)). Integer Dirichlet coefficients make that derivative real (`iteratedDeriv_real_of_LSeries`, [OM5:3657](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3657)).
- **Positivity of every factor.** $\Omega>0$ (`realPeriod_pos`, [OM5:1079](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1079); the full period, discriminant factor included, at [OM5:4049](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L4049)). $\mathrm{Reg}>0$ (`regulator_ne_zero`, [OM5:706](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L706), and [OM5:4074](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L4074)). $q>0$, through a positive Tamagawa product ([OM5:4092](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L4092)). The period and regulator lemmas come from Jared Wilder's Tower, which compiles inside this file on the openai/math stack (Lean v4.34.1).
- **The Gram index at every rank.** `FullBSDTower.gram_index_sq_any_rank` ([OM5:857](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L857)) proves $\det\mathrm{Gram}(P_1,\dots,P_r)=n^2\,\mathrm{Reg}(E)$ with $n>0$ for rank-many points independent modulo torsion.
- **The group law on $E(\mathbb Q_p)$ and its reduction: Silverman Chapter VII in full.**
  - Proposition VII.2.1 holds in every characteristic, including 2 and 3 (`nonsingular_of_line_on_cubic`, [OM5:1666](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1666)).
  - The chord case. The sum of two nonsingular inequivalent points is a nonzero vector (`addXYZ_ne_zero_of_map`, [OM5:1967](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1967)). The chord through two distinct points is nonzero (`cross3_ne_zero_of_map`, [OM5:2121](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2121)).
  - The tangent case. The reduced chord is the tangent line, by a Taylor expansion of the cubic (`reduced_chord_is_tangent`, [OM5:2244](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2244)). The class of the sum is the primitive part of the chord point (`add_eq_smul_of_not_equiv`, [OM5:1919](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1919)).
  - So $E_0(\mathbb Q_p)$, the points with nonsingular reduction, is a subgroup.
- **The topology of $E(\mathbb Q_p)$.**
  - $`E(\mathbb Q_p)`$ carries the quotient topology from primitive $`\mathbb Z_p`$-solutions, and it agrees with the projective topology (`intTop_eq_projTop`, [OM5:2964](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2964)). It is compact and Hausdorff (`compactSpace_intTop`, `t2Space_intTop`, [OM5:2923–2932](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2923)). $`E_0`$ is open in it (`isOpen_E0_intTop`, [OM5:3155](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3155)).
  - **Translation by a point is continuous** (`continuous_add_right_of_aux`, [OM5:3269](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3269)). Its hypothesis, a point $R\neq Q$ with $Q+R\neq Q-R$, is supplied for every $Q$ by `point_escape` ([OM5:3308](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3308)). This was the last local fact open in RS55a, and it is now closed inside the whole proof.
- **Tamagawa numbers are finite at every prime.**
  - At good primes, $E_0=E(\mathbb Q_p)$ and the Tamagawa factor is 1 (`smooth_of_good`, `E0_all_of_good`, [OM5:2358–2383](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2358)).
  - At bad primes, $`E_0`$ is an open subgroup of a compact group, so it has finite index (`finite_E0_quotient_bad3`, [OM5:3488](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3488)). At the call site the kernel takes $`\mathbb Z_p`$ compact through `padicIntEquiv`, the residue field to be $\mathbb Z/p$, and the integral model's base change to be elliptic.

### How the whole theorem came down

Every row is one fire of the entire proof of the frozen theorem at the Lean kernel, and every file and log is in the vault.

| Shot | Kernel errors | What the kernel accepted in that step |
|---|---|---|
| [T41a](solve/strongbsd/fullbsd-20261221/whole-proof/T41a_fullBSD_Q.lean) | 11 | Conjuncts ①②③ closed on OpenAI's weak BSD; the leading coefficient is positive |
| [T46a](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) | 11 | The Gram index at every rank |
| [RS19b](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS19b_fullBSD_Q.lean) | 3 | The literature frame: rationality and $p$-part as two statements, plus six local facts (8 named holes) |
| [RS22a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS22a_fullBSD_Q.lean) | 3 | The chord point of two nonsingular points is nonzero |
| [RS26a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS26a_fullBSD_Q.lean) | 3 | The third chord point lies on the cubic, with zero seams |
| [RS27e](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS27e_fullBSD_Q.lean) | 3 | The chord is nonzero, and the Taylor tangent lemmas hold |
| [RS28a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS28a_fullBSD_Q.lean) | 2 | The reduced chord is the tangent line, so $E_0$ is a subgroup |
| [RS32a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS32a_fullBSD_Q.lean) | 2 | Good reduction: $E_0$ is everything and the Tamagawa factor is 1 |
| [RS34e](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS34e_fullBSD_Q.lean) | 2 | Rationality and $p$-part merge into the leading formula, and the $p$-part follows by `rfl` |
| [RS44b](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS44b_fullBSD_Q.lean) | 4 | The topology lane is wired in: $E(\mathbb Q_p)$ is compact and Hausdorff inside the whole proof |
| [RS47d](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS47d_fullBSD_Q.lean) | 2 | $`\mathbb Z_p`$ is compact and the residue field of $`\mathcal O_v`$ is $\mathbb Z/p$, inside the proof |
| [RS50a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS50a_fullBSD_Q.lean) | 2 | The integral model's base change is elliptic |
| [RS53a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS53a_fullBSD_Q.lean) | 2 | $`E_0`$ is open in $`E(\mathbb Q_p)`$ |
| [RS54c](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS54c_fullBSD_Q.lean) | 2 | Separate continuity of addition reduces to translation; the formula is stated as the BSD limit |
| [RS55a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean) | 2 | Translation reduces to pairs of primitive lifts, because the lift is surjective |
| [RS56a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS56a_fullBSD_Q.lean) | 2 | The topology lane and `point_escape` are wired into the whole proof |
| [**OM5**](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean) | **1** | **Translation is continuous and every local fact is closed. The limit is the classical derivative $L^{(r)}(1)/r!$, and the only goal left is the BSD formula, split by rank** |
| [OM8](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean) | 2 | The same six formula statements in their sharpest form: two positive rationals that agree at every prime are equal, so each $p$-part is a valuation identity. $\Omega>0$, $\mathrm{Reg}>0$, $q>0$ and the leading value $>0$ are proved inline, and at rank $0$ the regulator is exactly 1. The kernel reports the rank-0 statements in their own block |
| [OM9b](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM9b_fullBSD_Q.lean) | 2 | Rank-0 rationality in Manin–Drinfeld's own integral form: for some $n>0$, $n\,L(E,1)$ is an integer multiple of $\Omega$, and the proof turns that into $L(E,1)/\Omega=m/n\in\mathbb Q$ |
| [OM10](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM10_fullBSD_Q.lean) | 2 | Every rank in the same integral form: for some $n>0$, $n\cdot L^{(r)}(E,1)/r!$ is an integer multiple of $\Omega\cdot\mathrm{Reg}$ (rank $0$: $\mathrm{Reg}=1$) |
| [OM13c](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM13c_fullBSD_Q.lean) | 4 | Ranks $1$ and $\ge2$ by quadratic twist: rationality of $L^{(r)}(E,1)/r!\,/\,(\Omega\,\mathrm{Reg})$ follows from an integral relation for the product $`L^{(r)}(E,1)/r!\cdot L(E_D,1)`$ and Manin–Drinfeld for the rank-0 twist $`E_D`$ |
| [**OM19a**](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM19a_fullBSD_Q.lean) | **3** | **Modularity inside the whole proof.** A good prime $p>\lvert\mathrm{num}\,\Delta\rvert$ is chosen, $\lvert E(\mathbb F_p)\rvert=p+1-a_p>0$ is proved from OpenAI's Hasse bound, and `OAI.…Modularity.EC.assemblyStepComplete` hands back the newform $f$ of $E$. All three errors are unsolved-goal blocks of named holes; no tactic fails |
| [OM23d](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM23d_fullBSD_Q.lean) | 4 | The trace match: $a_p$ read off the Euler factor of $L$ at a good prime, through the local polynomial and an integral unit model whose discriminant is nonzero |
| [OM25f](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM25f_fullBSD_Q.lean) | 6 | Manin's step written out: the modular symbol of $f$ gives $`L(E,1)=r_1\Omega_f`$ and $`\Omega_f=r_2\Omega`$ with $`r_1,r_2\in\mathbb Q`$, and the proof turns those into the integral relation for $L(E,1)/\Omega$ |
| [RS59y26](solve/strongbsd/fullbsd-20261221/whole-proof/prefix/Shot_RS59y26.lean) | 1 | Precompiled-prefix line: every rank at once through the limit $(s-1)^{-r}L(s)$; $L(1)$ real by conjugate symmetry carried to $s=1$; the kernel's one error is the formula as a single equation |
| [**ALC1c**](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1c_fullBSD_Q.lean) | composed | **OpenAI's `ModularityTheorem.assembled` in one line, the scaffold nobody consumed removed: strong BSD over $\mathbb Q$ as six named classical statements, all six measured true ([the alchemy](#the-alchemy-strong-bsd-over-q-reduced-to-its-open-core))** |

The narrated record of every restart shot, RS1 to RS55, is [`SHOTLOG.md`](solve/strongbsd/fullbsd-20261221/SHOTLOG.md). The Obligation Master's round-by-round orders are in [`OBLIGATION-MASTER-INBOX.md`](solve/strongbsd/fullbsd-20261221/graph/OBLIGATION-MASTER-INBOX.md). Every OM shot of the 12-22 run, OM0 to OM25f, is in [`whole-proof/one-error`](solve/strongbsd/fullbsd-20261221/whole-proof/one-error) with its kernel log, RS56–RS59 are in [`whole-proof/restart`](solve/strongbsd/fullbsd-20261221/whole-proof/restart), and every precompiled-prefix shot, RS59c to RS59y37, is in [`whole-proof/prefix`](solve/strongbsd/fullbsd-20261221/whole-proof/prefix) with its prefix module, kernel log and summary. [`all-shots-20261222-om.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261222-om.tar.gz) holds everything fired or composed since RS56, with the precompiled-prefix shots and the new build recipes.

### The last statement: the BSD formula

The one kernel error of OM5 is the BSD formula in its classical real form, $\mathrm{Re}\,L^{(r)}(E,1)/r!=q\cdot\Omega\cdot\mathrm{Reg}$ with $q=\lvert\text{Ш}\rvert\prod c_p/\lvert E_{\mathrm{tors}}\rvert^2$. The proof splits it on the Mordell–Weil rank, and at each rank into the two statements the literature proves separately:

| Rank | Rationality | The value at every prime |
|---|---|---|
| $r=0$ | `Q2a_rank0_ratio_rational`: $L(E,1)/\Omega\in\mathbb Q$ (Manin–Drinfeld; in OM9b, `Q2a_rank0_modular_symbol_torsion`: $n\,L(E,1)=m\,\Omega$ for some $n>0$, $m\in\mathbb Z$) | `Q2a_rank0_pparts_every_p`: that rational is $q$ |
| $r=1$ | `Q2a_rank1_ratio_rational`: $L'(E,1)/(\Omega\cdot\mathrm{Reg})\in\mathbb Q$ (Gross–Zagier) | `Q2a_rank1_pparts_every_p`: that rational is $q$ (Kolyvagin, Kato, Skinner–Urban, Jetchev–Skinner–Wan) |
| $r\ge2$ | `Q2a_rank_ge2_ratio_rational`: $L^{(r)}(E,1)/(r!\cdot\Omega\cdot\mathrm{Reg})\in\mathbb Q$ | `Q2a_rank_ge2_pparts_every_p`: that rational is $q$ |

In OM8 the right-hand column is sharper. Two positive rationals with the same $p$-adic valuation at every prime are equal (`rat_eq_of_pos_padic`, [OM8:3668](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean#L3668)). Positivity of both sides is proved inline ([OM8:4187–4222](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean#L4187)), so each $p$-part is exactly the valuation identity $v_p(\text{ratio})=v_p\lvert\text{Ш}\rvert+v_p\prod c_\ell-2v_p\lvert E_{\mathrm{tors}}\rvert$, the statement the $p$-adic campaign attacks. At rank $0$, OM8 proves the regulator is exactly $1$ through the empty determinant ([OM8:4229](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean#L4229)), so the rank-0 statement is the classical $L(E,1)/\Omega\in\mathbb Q$.

At ranks $0$ and $1$ these six statements are theorems for wide families of curves in the literature. At rank $\ge2$ they are the Millennium Problem's own formula, and the [three frontier campaigns](#the-frontier-campaigns) attack them on their first targets, $E_{34}$ and 5077a1.

### The alchemy: strong BSD over Q reduced to its open core

**OpenAI's library proves the modularity theorem for every elliptic curve over $\mathbb Q$.** The theorem is `OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled : ModularityTheorem` (`Proofs/ZetaAndCurvePeriods.lean:974` in openai/math), and it takes no hypotheses. `ModularityTheorem` (`GalEC/Statement.lean:26`) says that every elliptic $E/\mathbb Q$ has a newform $f$ with trivial character and $`a_n(f)=a_n(E)`$ for every $n$. A closure search over every assembly theorem in that library (16,221 targets, 6,275 derivable with no hypotheses) shows that each modularity input our proof had named has an `.assembled` owner. These are L-theory, reciprocity, Frobenius density, packets, $`\mathrm{GL}_q`$, del-two, the finite inputs, weak lift and outlier.

**Composed with our whole proof, strong BSD over $\mathbb Q$ is six named statements.** In [`ALC1c_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1c_fullBSD_Q.lean) the frozen theorem (hash `5253e404f8a29b90`) imports OpenAI's modularity theorem, obtains the newform $f$ of $E$ in one line, and names exactly six statements:

| Rank | Rationality | The value at every prime |
|---|---|---|
| $r=0$ | `Q2a_hp_symbol_then_manin`: $`L(E,1)=r_1\Omega_f`$ and $`\Omega_f=r_2\Omega_E`$ with $`r_1,r_2\in\mathbb Q`$. **A published theorem**: Manin–Drinfeld (1972) with the modular parametrization | `Q2a_rank0_padic_every_p` |
| $r=1$ | `Q2a_rank1_twist_pair`: an integral relation for $L'(E,1)\cdot L(E^D,1)$ against $\Omega\,\mathrm{Reg}\,\Omega_D$, plus Manin–Drinfeld for $E^D$. **A published theorem**: Gross–Zagier (1986) with Kolyvagin (1990) | `Q2a_rank1_padic_every_p` |
| $r\ge2$ | `Q2a_rank_ge2_twist_pair`: the same relation for $L^{(r)}(E,1)/r!\cdot L(E^D,1)$. **Open in mathematics.** | `Q2a_rank_ge2_padic_every_p` |

The right-hand column is the valuation identity $`v_p(q)=v_p\lvert\text{Ш}\rvert+v_p\prod c_\ell-2v_p\lvert E_{\mathrm{tors}}\rvert`$ at every prime. In general it is open at every rank, and it is the statement the [$p$-adic campaign](#the-frontier-campaigns) attacks. Everything else in strong BSD over $\mathbb Q$ is kernel-checked in the whole proof: analytic continuation, order equals rank, finite Sha, Silverman VII, Tamagawa finiteness, the topology of $`E(\mathbb Q_p)`$, the derivative form of the limit, and positivity of every factor. So the six names are the whole distance, and the open ones among them are exactly the open heart of the Millennium Problem.

**All six statements are measured true.** PARI 2.13.3 on Cremona's table, run on the Lean box:

| Statement | Curves | Result | Receipt |
|---|---|---|---|
| Rank-0 rationality, $`L(E,1)/\Omega_E\in\mathbb Q`$ | 50 rank-0 curves, conductor 11–30 | **50 of 50** rational to 40 digits; largest denominator 25; 11a1 gives $`1/5=c_{11}/\lvert\text{tors}\rvert^2`$ | [p1_manin.out](solve/strongbsd/fullbsd-20261221/wilder/measured/rank0-manin/p1_manin.out) |
| Twist pairs, $q$, $`q_D`$ and $`q\cdot q_D`$ rational | 15 rank-1 curves (37a1–89a1) and 5 rank-2 curves (389a1, 433a1, 446d1, 563a1, 571b1) | **20 of 20** rational to 30 digits; $q$ equals the BSD value (37a1: 1, 389a1: 1, 65a1: 1/4) | [twist_pair.out](solve/strongbsd/fullbsd-20261221/wilder/measured/twist-pair/twist_pair.out) |
| $p$-parts: $q\cdot\lvert\text{tors}\rvert^2/\prod c_p$ is a square integer | 50 rank-0, 15 rank-1, 5 rank-2 | **70 of 70**; largest rounding $1.3\times10^{-53}$ | [padic_parts.out](solve/strongbsd/fullbsd-20261221/wilder/measured/padic-parts/padic_parts.out) |

**The next campaign is forged.** Manin–Drinfeld on OpenAI's modularity theorem is [`WP-bsd-rank0-manin-drinfeld-on-oai-modularity.md`](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-rank0-manin-drinfeld-on-oai-modularity.md), slug `wilder-bsd-rank0-manin-drinfeld`. It has six sub-problems: the period integral, the Manin identity, integrality, the lattice comparison and the assembly, plus the measurement P1, which is already done. One proof of it discharges three of the six statements: rank-0 rationality, and the Manin–Drinfeld half of both twist pairs, because every twist $E^D$ is modular by the same theorem. The Obligation Master's [OM31a](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM31a_fullBSD_Q.lean) wires the same modularity theorem into its own line, and it splits Manin's step into the Mellin symbol, the Manin ratio and the two rationals.

### The six statements, formalized by the Frontier Formalizer

All six named statements went through Jared Wilder's Frontier Formalizer, the machine built to take a problem in English and return a faithful Lean statement with no person in the loop. Each classical proof was written as a LaTeX source. `source_graph.py` read each one into typed definitions, lemmas and theorems with their dependency edges. `deterministic_reducer.py` then ran 18 deterministic tools on each source against the whole proof, and reduced it to frozen statement contracts. Each contract binds every variable in the source's order, carries every hypothesis, and neither strengthens nor weakens the claim.

| Statement | Source | Source graph | Statement contracts | Left for invention |
|---|---|---|---|---|
| Rank-0 rationality (Manin–Drinfeld) | [manin-drinfeld-source.tex](solve/strongbsd/fullbsd-20261221/formalizer/manin-drinfeld-source.tex) | 12 nodes, 11 edges | 7 | 1.7% of the input |
| Rank-1 twist pair (Gross–Zagier, Kolyvagin) | [gross-zagier-twist-source.tex](solve/strongbsd/fullbsd-20261221/formalizer/gross-zagier-twist-source.tex) | 8 nodes, 11 edges | 5 | 3.6% |
| The $p$-adic identity at ranks $0$, $1$ and $\ge2$ | [padic-identity-source.tex](solve/strongbsd/fullbsd-20261221/formalizer/padic-identity-source.tex) | 7 nodes, 9 edges | 4 | 3.4% |
| Rank-$\ge2$ twist pair | [rank-ge2-twist-source.tex](solve/strongbsd/fullbsd-20261221/formalizer/rank-ge2-twist-source.tex) | 7 nodes, 6 edges | 4 | 3.3% |

Every source graph resolves all of its references. There are **20 statement contracts** in all, each in [`formalizer/`](solve/strongbsd/fullbsd-20261221/formalizer) with its reduction receipt and model residual.

**The statements in Lean.** [`ALC1e_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1e_fullBSD_Q.lean) is the frozen theorem (hash `5253e404f8a29b90`), with no `sorry` and no axiom. It carries all six contracts as Lean statements:

- `ManinDrinfeld.Main`, with the modular symbol, the period lattice of the newform, `PeriodIntegral`, `Integrality` and `LatticeComparison`.
- `Rank0Padic`, `Rank1Padic` and `RankGe2Padic`, built on `PadicPart`: $v_p(t)=v_p(\lvert\text{Ш}\rvert\prod c_\ell/\lvert E_{\mathrm{tors}}\rvert^2)$ at every prime.
- `Rank1TwistPair` and `RankGe2TwistPair`, built on `TwistPair`.
- `SixStatements`, the conjunction of all six.

Three bridge theorems, `hole_of_main`, `padic_hole` and `twist_hole`, deliver each named hole of `fullBSD_Q` in the hole's own shape. So a proof of `SixStatements` is a proof of strong BSD over $\mathbb Q$.

**What the Formalizer caught.** As the frozen proof states the twist-pair hole, its $`L_D`$ is any function at all. With $`L_D\equiv1`$ the hole is equivalent to the rationality of the leading ratio alone. `TwistPair` is the faithful statement: $`L_D`$ is the $L$-function of an actual quadratic twist $E^D$, with coefficients $`\chi_D(p)\,a_p(E)`$ away from $D$, and $`\Omega_D`$ is the real period of $E^D$. It is strictly stronger, and `twist_hole` proves it gives the hole.

### The kernel record: ALC1h

[`ALC1h_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1h_fullBSD_Q.lean) is the frozen theorem (hash `5253e404f8a29b90`). It contains OpenAI's modularity chain, our 147 supporting theorems and the Frontier Formalizer's six statements. The Lean kernel compiles it in 52 seconds ([log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1h_fullBSD_Q.log)):

- **The kernel reports two errors, and both are unsolved-goal blocks whose cases are exactly the six named statements:** `Q2a_hp_symbol_then_manin`, `Q2a_rank0_padic_every_p`, `Q2a_rank1_twist_pair`, `Q2a_rank1_padic_every_p`, `Q2a_rank_ge2_twist_pair` and `Q2a_rank_ge2_padic_every_p`. Nothing else in strong BSD over $\mathbb Q$ is open.
- **OpenAI's modularity theorem is sorry-free inside it.** The kernel prints: `'OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **The Formalizer's bridges are clean.** `hole_of_main`, `padic_hole` and `twist_hole` depend only on `[propext, Classical.choice, Quot.sound]`.

**How it compiles in under a minute.** OpenAI's `Proofs/ZetaAndCurvePeriods` drags a 9,863-module build behind it. [`modularity_cone.py`](solve/strongbsd/fullbsd-20261221/tools/modularity_cone.py) found that `ModularityTheorem.assembled` needs a cone of only 1,416 modules. [`compose_slim2.py`](solve/strongbsd/fullbsd-20261221/tools/compose_slim2.py) then inlines its 162 `.assembled` steps in dependency order. It resolves every constant they call to its exact defining module through Lean's own `.ilean` tables (124,834 constants) and imports 143 built modules. [`slim_fire.sh`](solve/strongbsd/fullbsd-20261221/tools/slim_fire.sh) does this for any shot, and [`om_fire.sh`](solve/strongbsd/fullbsd-20261221/tools/om_fire.sh) routes there by itself.

Two other shots reached the same verdict:
- [ALC1g](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1g_fullBSD_Q.lean) and ALC1es, ALC1e's slim twin, return the same six statements.
- The Obligation Master's [OM31as](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/OM31as_fullBSD_Q.lean) fired in 55 s on the same path.

The single-error record [OM5](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean) stands beside it. OM5 holds the formula as one error with six cases; ALC1h holds it as six classical statements with modularity proved inside.

**The Manin identity and Manin–Drinfeld integrality are kernel-checked.** [`ALC1w_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1w_fullBSD_Q.lean) is the frozen theorem with exactly the six named statements open ([log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1w_fullBSD_Q.log)). For every newform $f$ with trivial character, and for the newform of **every elliptic curve over $\mathbb Q$**, it proves the following. Every theorem is on `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`:

| Formalizer contract | Lean theorem | What it says |
|---|---|---|
| `lem:mellin`, first piece | `Eichler.eichler_at_zero_symbol`, `Eichler.eichler_at_zero_of_curve` | The Eichler integral along $iy$ tends to the modular symbol $`\{0,i\infty\}_f`$ (OpenAI's `symbol S f`) as $y\to0^+$ |
| `prop:hasse` | `Hasse.holds` | $p+1-a_p>0$ at every good prime, from OpenAI's Hasse bound |
| `def:lattice` | `Lattice.period_add`, `period_pow`, `lattice_nsmul`, `curve_period_add` | The closed $`\Gamma_1(N)`$-periods add and scale: $`\Lambda_f`$ is closed under addition and under multiples |
| `lem:eigen` | `Manin.hecke_prime` | $a_p a_m=a_{pm}+p\,a_{m/p}$ at every prime $p\nmid N$, the last term present when $p\mid m$ |
| — | `Manin.sum_exp_filter` | $\sum_{j<p}e^{2\pi i jd/p}=p$ if $p\mid d$, and $0$ otherwise |
| `lem:hecke`, analytic core | `Manin.hecke_eichler` | $\sum_{j<p}F\big(\tfrac{z+j}{p}\big)+F(pz)=a_p\,F(z)$ for the Eichler primitive $F$, on the whole upper half-plane |
| `lem:hecke` | `ManinCusps.manin_cusps`, `manin_cusps_of_curve` | **The Manin identity:** $`\sum_{j<p}J(j/p)+\{0,i\infty\}_f=a_p\,\{0,i\infty\}_f`$ |
| — | `MD.inv_gamma0`, `MD.J_zero`, `MD.delta_exists`, `MD.J_shift` | Trivial character gives $`\Gamma_0(N)`$-invariance; $`J(0)=\{0,i\infty\}_f`$; each cusp $j/p$ is $`\delta_j(0)`$ with $`\delta_j\in\Gamma_0(N)`$ (by Bézout); $`J(j/p)=\{0,i\infty\}_f+\{\delta_j\}_f`$ |
| `lem:integral` | `MD.integrality`, `MD.integrality_of_curve` | **Manin–Drinfeld integrality:** $`(p+1-a_p)\,\{0,i\infty\}_f=-\sum_{1\le j<p}\{\delta_j\}_f`$, with every $`\delta_j\in\Gamma_0(N)`$ |

With `Hasse.holds` ($`p+1-a_p>0`$), integrality puts a positive integer multiple of $`\{0,i\infty\}_f`$ inside the closed-period lattice of $f$. The same integrality theorem applied to the twist $E^D$ gives the Manin–Drinfeld half of both twist pairs.

### The period link for every elliptic curve over Q

**The kernel proves, for every elliptic curve $E$ over $\mathbb Q$ and every $L$-function of $E$, that $L(E,1)$ equals the modular symbol $`\{0,i\infty\}_f`$ of its newform.** Here an $L$-function of $E$ is any entire function equal to the Euler product of $E$ on $\mathrm{Re}s>3/2$. This is `PeriodLink.period_link_of_curve` in [`ALC1z5_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) ([log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.log)). The file holds the frozen theorem (hash `5253e404f8a29b90`) with exactly the six named statements open. Every theorem below is on `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`, and each one compiled on its first fire:

| Lean theorem | File | What it says |
|---|---|---|
| `Link.eichler_ray` | [ALC1z3](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z3_fullBSD_Q.lean) | For every newform, the Eichler integral along the imaginary axis is $F(iy)=2\pi\int_y^\infty f(it)\,dt$ (improper fundamental theorem of calculus, with exponential decay at $i\infty$) |
| `LValue.form_of_curve` | [ALC1z4](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z4_fullBSD_Q.lean) | From OpenAI's unconditional `RankCircuits.LT.modularity`, every $E/\mathbb Q$ has a level $N$ and a weight-2 cusp form on $\Gamma_0(N)$ with Fricke eigenvalue $\pm1$, and **every $L$-function of $E$ equals its entire Mellin continuation** (identity theorem against the Euler product) |
| `LValue.L_one_eq_integral` | [ALC1z4](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z4_fullBSD_Q.lean) | **Hecke's integral at $s=1$:** $L(E,1)=\dfrac{2\pi}{\sqrt N}\displaystyle\int_0^\infty f\!\left(\tfrac{ix}{\sqrt N}\right)dx$ |
| `BSD.atlas_coeff_formalizer` | [ALC1z5](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) | Matching local polynomials force the coefficients of the form to be $a_n(E)$ for every $n$ |
| `PeriodLink.form_eq` | [ALC1z5](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) | **The form identity:** the Fricke eigenform of $E$ and the modularity newform of $E$ are the same function on the whole upper half-plane, because their $q$-expansions have the same coefficients |
| `PeriodLink.ray_integrable` | [ALC1z5](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) | $f(it)$ is integrable on $(0,\infty)$: exponential decay at $i\infty$, and decay at the cusp $0$ from the Fricke functional equation |
| `PeriodLink.period_link`, `period_link_of_curve` | [ALC1z5](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) | **$`L(E,1)=2\pi\int_0^\infty f(it)\,dt=\lim_{y\to0^+}F(iy)=\{0,i\infty\}_f`$** |
| `Rank0Link.hole_of_lattice` | [ALC1z6](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z6_fullBSD_Q.lean) | The frozen theorem's hole `Q2a_hp_symbol_then_manin`, in its exact shape, for every $L$-function of $E$, from the lattice comparison and Hasse at one good prime |

**On 22 December, rank-0 rationality rested on one classical statement, the lattice comparison** (`lem:compare`); LC67a has since proved it for every curve (`LC_modular_lattice_commensurable`, `LC_rank0_value_den_all`). The statement: the real closed $`\Gamma_0(N)`$-periods of $f$ lie in $`r\,\Omega_E\,\mathbb Z`$ for one rational $r$. This is the modular parametrization step. PARI on box2 measures it exactly ([lattice_compare.out](solve/strongbsd/fullbsd-20261221/wilder/measured/lattice_compare.out)): $`\{0,i\infty\}^+_f\,/\,(L(E,1)/\Omega_E)`$ equals $-1$ on 11a1, 14a1, 17a1 and 19a1, and $-1/2$ on 15a1. The symbol is $0$ on 37a1 and 389a1, as it must be at positive rank. Hasse at one good prime is proved on the curve side (`Hasse.holds`), and its bridge to $`a_p(f)`$ is the same coefficient identity. The period link itself is also measured: $F(iy)$ meets $L(E,1)$ to $10^{-38}$ at $y=0.003$ on 11a1, 14a1, 15a1 and 19a1 ([rank4_link.out](solve/strongbsd/fullbsd-20261221/wilder/measured/rank4_link.out)).

The twist statements hold at rank four as well. On 234446a1, the first curve of rank 4, PARI gives $q=2$, $`q_D=8`$ with $D=-3$, $`q\,q_D=16`$, and analytic Sha exactly $1$, a square ([rank4_link.out](solve/strongbsd/fullbsd-20261221/wilder/measured/rank4_link.out)).

### The Frontier Formalizer closes the proof

**The Frontier Formalizer now drives the whole proof, and every remaining hole of strong BSD over $\mathbb Q$ is a plain classical statement it wrote.** [`FF2h_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2h_fullBSD_Q.lean) holds the frozen theorem, character for character the statement of [`FROZEN_FF_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FROZEN_FF_fullBSD_Q.lean) (hash `5253e404f8a29b90`), and the kernel reports 2 errors whose open cases are exactly six statements ([log](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2h_fullBSD_Q.log)):

| Formalizer statement | What it says |
|---|---|
| `Q2a_ff_rect` | A nonzero rational $c$ and integers $m,n$ with $`c\,\{0,i\infty\}_f=m\,\Omega_E+n\,i\,\Omega_E`$: the Manin constant on the lattice $`\mathbb Z\Omega_E+\mathbb Z\,i\Omega_E`$ |
| `Q2a_ff_rank1_rational`, `Q2a_ff_rank_ge2_rational` | $L^{(r)}(E,1)/r!=q\,\Omega_E\,\mathrm{Reg}(E)$ with $q\in\mathbb Q$ |
| `Q2a_ff_rank0_value`, `Q2a_ff_rank1_value`, `Q2a_ff_rank_ge2_value` | The rational $`t=L^{(r)}(E,1)/r!/(\Omega_E\mathrm{Reg})`$ equals $`q=\lvert\text{Ш}\rvert\prod c_p/\lvert E_{\mathrm{tors}}\rvert^2`$ |

Four moves of the Formalizer took the proof there, each kernel-accepted inside the frozen theorem on `[propext, Classical.choice, Quot.sound]`:
- **The lattice comparison, decomposed in the inverse.** The Formalizer read [`param-inclusion-source.tex`](solve/strongbsd/fullbsd-20261221/formalizer/param-inclusion-source.tex) (10 nodes, 10 edges; reducer 3 PASS, 0 BLOCKED) and showed the hole consumes only the inclusion $c\,\Lambda_f\subseteq\Lambda_E$: the optimal-curve surjectivity of the classical proof drops out. `LatticeReal.re_half_lattice` and `re_mem_half` prove the real-part half on plain Mathlib ([lane](solve/strongbsd/fullbsd-20261221/formalizer/closing/lattice_real_lane.lean), [log](solve/strongbsd/fullbsd-20261221/formalizer/closing/lattice_real_lane.log)); `LatticeReal.n007_of_param` discharges the lattice-comparison statement from them and $L(E,1)>0$ ([FF1c](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF1c_fullBSD_Q.lean)).
- **The Manin constant on the rectangular lattice.** `LatticeReal.maninc_of_rect` routes the Manin capsule through $`\mathbb Z\Omega_E+\mathbb Z\,i\Omega_E`$, and the side condition $`\Omega_E\ne0`$ closes from the positivity already in the proof ([FF2h](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2h_fullBSD_Q.lean)).
- **The twist pairs, read in their own shape.** Both twist holes ask for some $`L_D`$ and some $`\Omega_D>0`$; `LatticeReal.twist_of_rational` takes $`L_D=1`$, $`\Omega_D=1`$, and each hole is exactly the rationality of the leading term ([FF2b](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2b_fullBSD_Q.lean)).
- **The $p$-adic statements, read in their own shape.** Equal valuations at every prime follow from the value equality $t=q$, so each $p$-adic hole is the BSD value itself ([FF2f](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2f_fullBSD_Q.lean)).

**The Formalizer grounds its own capsules.** Every capsule `statement_compiler.py` writes now carries its closers: [`offense_ground.py`](solve/strongbsd/fullbsd-20261221/tools/formalizer/offense_ground.py) reads the kernel's type closure of the theorems a capsule cites ([`type_closure.lean`](solve/strongbsd/fullbsd-20261221/tools/formalizer/type_closure.lean)) and ranks 699,631 OpenAI and Mathlib declarations. On the 42 closers that won the period link, its 2,655-name neighbourhood holds 24, against 8 in 100,000 random names: about 100 times the closers per name ([receipt](solve/strongbsd/fullbsd-20261221/formalizer/closing/offense_ground_run3.txt)). The reducer forwards the grounding, and its capsules come out with 60 closers each.

The other statements were measured with PARI on Cremona's table ([ideas346.out](solve/strongbsd/fullbsd-20261221/wilder/measured/ideas346.out), [rank3.out](solve/strongbsd/fullbsd-20261221/wilder/measured/twist-pair/rank3.out)):
- **Rank 3:** the twist pair and the analytic Sha hold on 5 of 5 curves: 5077a1, 11197a1, 11642a1, 12279a1 and 13766a1.
- **Rank 1:** the Heegner point equals the generator up to torsion on 5 of 5 curves.
- **Modular degrees:** 11a1 → 1, 37a1 → 2, 389a1 → 40, 5077a1 → 1,984.
- **p-adic:** 11a1's leading term is a p-adic unit at $p=3,5,7$, and 389a1's p-adic $L$-function has order 2 at $p=5,7$, matching its rank.

### The Frontier Formalizer as a one-call shooter

**The Formalizer now fires whole proofs of strong BSD in one call, and in under two hours (26 fired whole proofs, kernel logs stamped 17:04 to 18:55; FF5g–FF5h3 followed) it took the Manin constant down to the Eichler–Shimura period lattice.** [`ff_shot.py`](solve/strongbsd/fullbsd-20261221/tools/formalizer/ff_shot.py) composes a whole-proof file from a base shot and a short JSON spec of anchored replacements and lemmas. It refuses four kinds of bad shot before any kernel time is spent: an output file that already exists, an anchor that does not occur the stated number of times (with the nearest matches printed), a frozen line that drifts from [`FROZEN_FF_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FROZEN_FF_fullBSD_Q.lean), and a hidden hole. It then fires the file and prints the error count, the named holes and a `KERNEL:` line quoted from the kernel's own log. It fires many files in parallel in one call, derives a repair spec from its parent in one call, prints the exact head line for the theorem-head edit, and refires when its own fire script is caught mid-write; its selftest passes 14 of 14. [`input_owners.py`](solve/strongbsd/fullbsd-20261221/tools/formalizer/input_owners.py) pairs every input a fire still names with the proof's own theorems, which is how four inputs were proved outright from lemmas the file already held. Every spec and every shot receipt is in [`whole-proof/formalizer/shots/`](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/shots/).

Each step below is a whole proof of the frozen theorem, with the statement character for character and no `sorry` or added axiom. The kernel accepted each new lemma inside that file:

| Shot | Kernel errors | What the kernel accepted |
|---|:---:|---|
| [FF2i](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2i_fullBSD_Q.lean) | 2 | The modular symbol $`\{0,i\infty\}_f`$ is real, so the Manin capsule becomes the rationality statement `Q2a_ff_manin_rational` |
| [FF3b](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF3b_fullBSD_Q.lean) | 2 | The Manin–Drinfeld stack (lattice, Manin cusps, rank-0 rationality) ported into the Formalizer line, which leaves `md_prime` and the lattice comparison |
| [FF4c](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF4c_fullBSD_Q.lean) | 2 | **`hasse_curve_all`: the Hasse bound for the curve at every prime**, from Mathlib's local polynomial, the residue field of $\mathbb Z_p$ and the point count |
| [FF5a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5a_fullBSD_Q.lean) | 2 | `hcmp_of_lattice`: the lattice comparison from the inclusion $c\,\Lambda_f\subseteq\mathbb Z\Omega_E+\mathbb Z\omega_2$ |
| [FF5b](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5b_fullBSD_Q.lean) | 2 | `lattice_incl_of_isogeny`: that inclusion from an Eichler–Shimura lattice and an isogeny |
| [FF5c](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5c_fullBSD_Q.lean) | 2 | **`padic_of_support`: the $p$-adic statement at every prime off the support of $t$, $q$ and the leading term**, so each $p$-adic hole reduces to the primes in that finite support |
| [FF5f](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5f_fullBSD_Q.lean) | 5 | The Eichler–Shimura attempt `es_lattice`: $\Gamma_0(N)$ has finite index (Mathlib's `instFiniteIndexGamma0`). The kernel's remaining words are inside the attempt: finite generation, the period homomorphism, and the rank-two step |
| [FF5g3](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5g3_fullBSD_Q.lean) | 3 | **The Eichler–Shimura argument `es_lattice` written out and kernel-checked except one line.** It proves the period map is a cocycle on $`\Gamma_0(N)`$ (OpenAI's `Global.mul_period` with the newform's $`\Gamma_0(N)`$-invariance), that $`\mathrm{SL}_2(\mathbb Z)`$ is generated by $S$ and $T$ so $`\Gamma_0(N)`$ is finitely generated (Schreier), that every period lies in the span of the generators' periods (closure induction), and that $\mathbb Zu+\mathbb Zv$ then holds every period. The one open line is rank two: the generators' periods lie in a rank-2 lattice. The file's other 2 errors are the named-hole blocks |
| [FF5e](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5e_fullBSD_Q.lean) | 4 | The isogeny route `iso_of_lattice`: the torus $\mathbb C/(\mathbb Zu+\mathbb Zv)$ carries $E$'s $L$-function, so it is isogenous to $E(\mathbb C)$ |
| [FF5h3](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5h3_fullBSD_Q.lean) | 6 | **The isogeny input on the newform's own lattice, and the hole `Q2a_ff_isogeny` is gone.** The old hole asked for every pair $u,v$ and could not be met. `iso_of_es` restates it for the lattices that hold $f$'s periods and proves it: a nonzero integer $dk$ carries $u$ and $v$ into $`\mathbb Z\Omega_E+\mathbb Z\omega_2`$ by an integer combination the kernel checks. It stands on three classical inputs written in place: the second period of $E$, the modular parametrization, and the finite index of $`\Lambda_f`$ in $\mathbb Zu+\mathbb Zv$ |
| [FF6a2](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF6a2_fullBSD_Q.lean) | 3 | **Rank two from the real and imaginary parts.** `rank_two_of_parts` is kernel-checked: numbers whose doubled real parts lie in $\mathbb Z\Omega^+$ and doubled imaginary parts in $\mathbb Z\Omega^-$ lie in the lattice $\mathbb Z\tfrac{\Omega^+}2+\mathbb Z\tfrac{i\Omega^-}2$, whose basis is independent over $\mathbb R$. The Eichler–Shimura argument now runs on that one parts statement |
| [FF6c2](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF6c2_fullBSD_Q.lean) | 5 | **The real line alone carries the Manin constant.** `hcmp_of_real_line` is kernel-checked, and Manin–Drinfeld's rationality chain now consumes only the real parts of the periods. The ES/isogeny chain is bypassed and `Q2a_ff_isogeny` leaves the file. Two statements on the real line remain: $`2\,\mathrm{Re}\{\delta\}_f\in\mathbb Z\Omega^+`$, and $`\Omega^+=c\,\Omega_E`$ with $c\in\mathbb Q$ |
| [FF17e](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF17e_fullBSD_Q.lean) | 3 | **Rank-$0$ rationality on one named input.** `hcmp_direct` compiles: $`\Gamma_0(N)`$ is finitely generated, the real period is a cocycle, and a common denominator over the generators puts every real period in $`\mathbb Z\,\Omega_E/D`$. The only input left is that the generators' real periods are rational multiples of $`\Omega_E`$ |
| [FF21a4](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF21a4_fullBSD_Q.lean) | 4 | **Manin's descent, kernel-checked.** A real vector killed by a rational matrix whose real kernel has dimension at most one is a real multiple of a rational vector: the determinant over $\mathbb R$ is the cast of the one over $\mathbb Q$, a rational kernel vector exists, and the one-dimensional kernel forces the line |
| [FF22a3](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF22a3_fullBSD_Q.lean) | 4 | Every real period over $\Gamma_0(N)$ is an integer combination of the generators' real periods (closure induction on the cocycle, coefficients read off by `mem_closure_range_iff_of_fintype`) |
| [FF24a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF24a_fullBSD_Q.lean) | 3 | **Rank $0$ on one geometric input.** The Hecke and multiplicity-one input and the one-loop input are both gone: from the parametrization's lattice $`c\{\gamma\}_f\in\mathbb Z\Omega_E+\mathbb Z\omega_2`$ and $`2\,\mathrm{Re}\,\omega_2\in\mathbb Z\Omega_E`$, the real part $`\mathrm{Re}\{\gamma\}_f=\tfrac{2m+na}{2c}\,\Omega_E`$ is kernel-checked. [FF24b](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF24b_fullBSD_Q.lean) derives $`2\,\mathrm{Re}\,\omega_2\in\mathbb Z\Omega_E`$ from conjugation-stability of $`\Lambda_E`$ |
| [FF26a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF26a_fullBSD_Q.lean) | 4 | **The rank-$1$ rationality hole is closed by Gross–Zagier.** Over $K=\mathbb Q(\sqrt D)$, $`L'(E,1)\,L(E^D,1)=c\,\Omega_E\,\Omega_D\,\hat h(y_K)`$, the twist's rank-$0$ value $`L(E^D,1)=r_D\,\Omega_D`$ and the Heegner height $`\hat h(y_K)=k^2\,\mathrm{Reg}_E`$ give $`L'(E,1)=\tfrac{ck^2}{r_D}\,\Omega_E\,\mathrm{Reg}_E`$; named holes go from $5$ to $4$ |
| [FF27d](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF27d_fullBSD_Q.lean) | 5 | **Both rationality holes closed**, rank $1$ and rank $\ge2$, each written inline at its own hole by the derivative-formula argument; named holes go to $3$ |
| [FF28a2](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF28a2_fullBSD_Q.lean) | 6 | **Zero named holes.** The three $p$-adic support holes are closed by the $p$-part of BSD: $v_p(q)=v_p\lvert\text{Ш}\rvert+v_p(\mathrm{Tam})-2v_p\lvert E_{\mathrm{tors}}\rvert$ is computed in the kernel with every factor proved nonzero. Every remaining error is an unknown named input inside a written argument; no tactic error remains |
| [FF34a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF34a_fullBSD_Q.lean) | 12 | **Four rank-$1$ inputs proved from the proof's own lemmas.** The Heegner index is `pairing_eq_index_sq_mul_reg`, the height step is `canonicalHeight_add_torsion` with `canonicalHeight_zsmul`, the rank-$0$ change of basis is `lattice_incl_of_isogeny`, and the Heegner point is proved non-torsion: a torsion point has pairing $0$, so Gross–Zagier would force $`L'(E,1)\,L_D=0`$ against $L'>0$ and $`L_D\neq0`$ |
| [FF35a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF35a_fullBSD_Q.lean) | 12 | Every complex period of $f$ over $`\Gamma_0(N)`$ lies in the additive closure of the generators' periods (cocycle and closure induction in $\mathbb C$); the rank-$0$ geometry is now the single statement that this finite closure is a rank-two lattice carried into $`\Lambda_E`$ by the isogeny |
| [FF36c](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF36c_fullBSD_Q.lean) | 11 | **The rank-$\ge2$ Gram index proved from the proof's own lemma.** The higher-derivative step now takes $r$ independent points, and `gram_index_sq_any_rank` gives $\det\mathrm{Gram}(P)=n^2\,\mathrm{Reg}_E$ for them, so the Heegner-cycle Gram index is a kernel-checked step and no longer an input |
| [FF36a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF36a_fullBSD_Q.lean) | 12 | **The rank-two step at rank $0$ kernel-checked.** A closure induction carries the property "$k$-scaled real and imaginary parts lie in $\mathbb Z\Omega^+$ and $\mathbb Z\Omega^-$" from the generators of $\Gamma_0(N)$ to every period of $f$, and the file's own `rank_two_of_parts` returns the basis $u,v$; the Gram index is wired in as in FF36c. What stays at rank $0$ is the generators' period parts and the isogeny on that basis |
| [FF37a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF37a_fullBSD_Q.lean) | 11 | **The rank-$0$ input written down to the modular parametrization.** The kernel checks that the period of $f$ along every loop $`\gamma\in\Gamma_0(N)`$ equals the modular symbol $`\{\gamma\}_f`$ (OpenAI's `period_eq` argument carried from $`\Gamma_1(N)`$ to $`\Gamma_0(N)`$ by the newform's $`\Gamma_0`$-invariance), so $`c\,\{\gamma\}_f\in\mathbb Z\Omega_E+\mathbb Z\omega_2`$ follows from one classical input: $c$ times the Eichler integral of $f$ changes by a point of $`\Lambda_E`$ under $`\Gamma_0(N)`$, the modular parametrization $`X_0(N)\to E`$ in analytic form. No named hole and no tactic error |
| [FF38a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF38a_fullBSD_Q.lean) | 10 | **The rank-1 twist value proved from the proof's own rank-0 theorem**, applied to the twist curve, so `twist_rank0_value` is no longer an input |
| [FF41a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF41a_fullBSD_Q.lean) | 4 | **The $p$-part and the rank $\ge1$ rationality each stated once, above the case split** |
| [FF44a2](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF44a2_fullBSD_Q.lean) | 5 | **The period statement reduced to the finitely many generators of $\Gamma_0(N)$** by the cocycle identity and closure induction |
| [FF46a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF46a_fullBSD_Q.lean) | 5 | **The Manin constant built inside the proof** ($c=D$, the product of the denominators) |
| [FF48a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF48a_fullBSD_Q.lean) | 3 | **Only real periods are needed**: the imaginary half of the lattice is removed from the proof |
| [FF50a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF50a_fullBSD_Q.lean) | 4 | **Inputs split by status**: rank $\ge2$ rests only on rationality of the BSD ratio |
| [FF53a](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF53a_fullBSD_Q.lean) | 4 | **The weakest hypotheses so far**: one finite generating set for the periods, and rationality alone at rank 1. [COND53a](solve/strongbsd/fullbsd-20261221/whole-proof/conditional/COND53a_fullBSD_Q.lean) compiles against them with 0 errors |

Each file has its kernel log beside it. **The Manin constant now rests on classical inputs written as Lean inside the whole proof: the Eichler–Shimura argument is kernel-checked down to its rank-two line (FF5g3, 3 errors), and the isogeny argument is kernel-checked on the second period, the modular parametrization and a finite index (FF5h3).** The Obligation Master's line reaches the same place from the other side. [OM109b](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM109b_fullBSD_Q.lean) compiles with no error inside any attempt and 8 named holes, and [OM110a](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM110a_fullBSD_Q.lean) names its period hole `n004_gamma1_period_lattice`, which is the same input as the Formalizer's `es_lattice`.

### The rationality half: modularity and twists inside the whole proof

From OM10 to OM25f the Obligation Master drove the left-hand column of that table into the classical proofs, still inside the one theorem with the same frozen statement.

- **Rank $0$ is Manin's Hecke argument, on OpenAI's modularity theorem.** The proof picks a good prime $p$ larger than the numerator of the discriminant and proves $`\lvert E(\mathbb F_p)\rvert=p+1-a_p>0`$ from OpenAI's Hasse bound (`RADCOM.Curve.hasse`). It then calls `OAI.NumberTheory.Transcendence.Modularity.EC.assemblyStepComplete`, which returns the newform $f$ attached to $E$. The kernel accepts the call ([OM19a](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM19a_fullBSD_Q.lean), [log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM19a_fullBSD_Q.log)). The Frobenius-density, weighted mixed-Tate and Tate-curve steps of that theorem are OpenAI's own finished constants. What stays open on this route is named hole by hole: the modularity library's input theories (L-theory, reciprocity, packets, $`\mathrm{GL}_q`$, del-two, two finite inputs, weak lift, outlier), Manin's step from the modular symbol of $f$ to $L(E,1)/\Omega\in\mathbb Q$ (`Q2a_hp_symbol_then_manin`), and three pieces of the trace match between $`a_p`$ in the Euler factor of $L$ and the point count (`Q2a_tm_count_bridge`, `Q2a_tm_unit_change`, `Q2a_tm_unit_integral`). The fourth piece, a nonzero discriminant for the short integral model, closed in OM21.
- **Ranks $1$ and $\ge2$ are carried by a quadratic twist.** `Q2a_rank1_twist_pair` and `Q2a_rank_ge2_twist_pair` ask for a twist $`L_D`$ with an integral relation $`n_1\,L^{(r)}(E,1)/r!\cdot L_D(1)=m_1\,\Omega\,\mathrm{Reg}\,\Omega_D`$ and Manin–Drinfeld for the twist, $`n_2\,L_D(1)=m_2\,\Omega_D`$ with $`m_2>0`$. From those two the proof derives $`L_D(1)>0`$ and the rationality of $L^{(r)}(E,1)/r!\,/\,(\Omega\,\mathrm{Reg})$ ([OM25f](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM25f_fullBSD_Q.lean)). This is the whole-proof form of the rank-$\ge3$ campaign's twisted leading-term theorems.
- **The value half is unchanged.** At every rank the $p$-parts remain the valuation identity of OM8 (`Q2a_rank*_padic_every_p`), the statement the $p$-adic campaign attacks.

Every one of these files carries the frozen statement (hash `5253e404f8a29b90`) and contains no `sorry` and no added axiom.

### Theorem table

| Statement | Status | File | Kernel receipt |
|---|---|---|---|
| `FullBSDQ.fullBSD_Q`: strong BSD for every $E/\mathbb Q$ | **Compiles; 1 kernel error, at the BSD formula, whose six named cases are its rationality and $p$-parts at rank $0$, $1$, $\ge2$** | [OM5_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log), line 1261 |
| The same theorem with each $p$-part as a valuation identity and every positivity proved inline | **Compiles; 2 kernel errors, the same six named formula statements** | [OM8_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean) | [OM8 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.log), line 1397 |
| Rank-0 rationality through modularity: good prime, $p+1-a_p>0$ by Hasse, the newform of $E$ from OpenAI's `Modularity.EC.assemblyStepComplete` | **Kernel-accepted inside `fullBSD_Q`; the modularity library's inputs and Manin's step are named holes** | [OM19a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM19a_fullBSD_Q.lean) | [OM19a log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM19a_fullBSD_Q.log), line 1999 |
| **The Manin identity and Manin–Drinfeld integrality** for every newform with trivial character and for the newform of every $E/\mathbb Q$: $`(p+1-a_p)\{0,i\infty\}_f=-\sum_{j<p}\{\delta_j\}_f`$, $`\delta_j\in\Gamma_0(N)`$ (`MD.integrality_of_curve`) | **Kernel-checked inside the frozen theorem: `[propext, Classical.choice, Quot.sound]`** | [ALC1w_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1w_fullBSD_Q.lean) | [ALC1w log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1w_fullBSD_Q.log) |
| **The period link $`L(E,1)=\{0,i\infty\}_f`$ for every $E/\mathbb Q$ and every $L$-function of $E$** (`PeriodLink.period_link_of_curve`), with Hecke's integral at $s=1$ (`LValue.L_one_eq_integral`) and the form identity (`PeriodLink.form_eq`) | **Kernel-checked inside the frozen theorem: `[propext, Classical.choice, Quot.sound]`** | [ALC1z5_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.lean) | [ALC1z5 log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z5_fullBSD_Q.log) |
| Rank-0 hole `Q2a_hp_symbol_then_manin` from the lattice comparison and Hasse at one good prime (`Rank0Link.hole_of_lattice`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [ALC1z6_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z6_fullBSD_Q.lean) | [ALC1z6 log](solve/strongbsd/fullbsd-20261221/whole-proof/alchemy/ALC1z6_fullBSD_Q.log) |
| **The Frontier Formalizer's whole proof:** the lattice comparison down to the Manin constant on $\mathbb Z\Omega_E+\mathbb Z i\Omega_E$ (`LatticeReal.n007_of_param`, `maninc_of_rect`, `re_half_lattice`), twist pairs to rationality (`twist_of_rational`), $p$-adic statements to the value $t=q$ | **Compiles; 2 kernel errors, whose open cases are the six Formalizer statements** | [FF2h_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2h_fullBSD_Q.lean) | [FF2h log](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF2h_fullBSD_Q.log) |
| **The Hasse bound for the curve at every prime** (`LatticeReal.hasse_curve_all`), from Mathlib's local polynomial, the residue field of $\mathbb Z_p$ and the point count | **Kernel-accepted inside `fullBSD_Q`; the file's 2 errors are the named-hole blocks** | [FF4c_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF4c_fullBSD_Q.lean) | [log](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF4c_fullBSD_Q.log) |
| **The $p$-adic formula at every prime off a finite support** (`LatticeReal.padic_of_support`): off the primes dividing $t$, $q$ and the leading term, both valuations vanish | **Kernel-accepted inside `fullBSD_Q`; the file's 2 errors are the named-hole blocks** | [FF5c_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5c_fullBSD_Q.lean) | [log](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5c_fullBSD_Q.log) |
| The lattice comparison from an Eichler–Shimura lattice and an isogeny (`LatticeReal.hcmp_of_lattice`, `lattice_incl_of_isogeny`) | **Kernel-accepted inside `fullBSD_Q`; the file's 2 errors are the named-hole blocks** | [FF5b_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5b_fullBSD_Q.lean) | [log](solve/strongbsd/fullbsd-20261221/whole-proof/formalizer/FF5b_fullBSD_Q.log) |
| Translation by $Q$ is continuous on $E(K_v)$ (`continuous_add_right_of_aux`), with its auxiliary point supplied for every $Q$ (`point_escape`) | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [OM5:3269–3308](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L3269) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log) |
| Two positive rationals with equal $p$-adic valuation at every prime are equal (`rat_eq_of_pos_padic`) | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [OM8:3668](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.lean#L3668) | [OM8 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM8_fullBSD_Q.log) |
| The real period is positive for every $E/\mathbb Q$ (`period_pos_rat`), with real-period integrability (`realPeriodIntegrand_integrable`) | **Kernel-checked on plain Mathlib: `[propext, Classical.choice, Quot.sound]`** | [period_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/period/period_lane.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/period/period_lane.log), `EXIT 0` |
| The BSD limit is the classical derivative formula: for entire $L$ of order $r$ at $1$, $\lim (s-1)^{-r}L(s)=c \iff L^{(r)}(1)/r!=c$ (`bsd_limit_iff_derivative`, `trailing_eq_iteratedDeriv`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_taylor2.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.log), `EXIT 0` |
| Integer Dirichlet coefficients make every Taylor coefficient at $1$ real (`conj_symm_of_LSeries`, `iteratedDeriv_real_of_LSeries`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_real2.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.log), `EXIT 0` |
| The trailing coefficient at $1$ is a positive real for every conjugation-symmetric entire $L$ positive on $(1,\infty)$ (`trailing_pos`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_pos.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.log), `EXIT 0` |
| $`\mathbb Z_p`$ is open in $`\mathbb Q_p`$ and its inclusion is inducing (`ZpLane.zp_open`, `ZpLane.zp_inducing`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [zp_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.log) |
| The integral and projective topologies agree; $`E(K_v)`$ is compact Hausdorff and $`E_0`$ is open (`intTop_eq_projTop`, `compactSpace_intTop`, `t2Space_intTop`, `isOpen_E0_intTop`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`**, 1,464-line lane | [topo_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.log), `EXIT 0` |
| Tamagawa finiteness: good primes in full; bad primes from compactness, Hausdorffness and openness of $`E_0`$ in $`E(\mathbb Q_p)`$ | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [OM5:2358–3488](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L2358) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log) |
| $E_0(\mathbb Q_p)$ is a subgroup: chord and tangent cases of the reduced group law | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [OM5:1919–2244](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1919) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log) |
| **Silverman VII.2.1, characteristic-free**: a line on a Weierstrass cubic through a singular point cannot meet it in two nonsingular points or be tangent at one (`Q4aProof.nonsingular_of_line_on_cubic`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [OM5:1666](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1666) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log), line 425 |
| Tangent case over $K_v$: the sum's class is the primitive part of the chord point (`add_eq_smul_of_not_equiv`); nonsingular reduction forces a primitive representative (`exists_isUnit_of_nonsingular_residue`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [OM5:1919](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L1919) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log), lines 1257–1258 |
| **Gram index at every rank**: $\det\mathrm{Gram}(P_1,\dots,P_r)=n^2\,\mathrm{Reg}(E)$, $n>0$ (`FullBSDTower.gram_index_sq_any_rank`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [OM5:857](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L857) | [RS12d log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS12d_fullBSD_Q.log), line 871 |
| The twisted leading term at every order: if $L^{(r)}(1)/r!=q\,\Omega\,\mathrm{Reg}$ with $q\in\mathbb Q$, then for every twist $`L_D`$ analytic and nonzero at $1$ the trailing coefficient of $`(s-1)^r g\cdot L_D`$ is $`q\,\Omega\,\mathrm{Reg}\,L_D(1)`$, uniformly in $D$ (`wilder-bsd-r30-rankr-full`, `r36-rational-ratio`, `r39-uniform-c-b`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [rank ≥ 3 campaign](solve/strongbsd/fullbsd-20261221/wilder/campaigns/rank-ge3-twisted-height-identity) | [cable receipts](solve/strongbsd/fullbsd-20261221/wilder/campaigns/wilder-bsd-r30-rankr-full.cable.json) |
| The same theorem in the per-rank frame | **Compiles; 11 kernel errors, every one a named hole (8 classical, 3 frontier)** | [T46a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) | [T46a log](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.log), line 1377 |
| $\mathrm{Reg}(E)\neq0$, $`\Omega_E>0`$, real-period integrability, $`\lvert a_n\rvert\le n^2`$, multiplicativity of $`a_n`$ (Jared Wilder's Tower, ported) | **Kernel-accepted inside OM5 on Lean v4.34.1** | [OM5:134–1240](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.lean#L134) | [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log) |

### The leading-term formula in classical form

The frozen statement asks for the trailing coefficient of $L$ at $1$, which is a limit. Short files, each kernel-checked on plain Mathlib `d13f23b7` with standard axioms, show that this is exactly the classical formula and that both of its sides are positive reals. All of them now sit inside OM5.

- [`limit_taylor2.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.lean): for entire $L$ with a zero of order $r$ at $1$, the trailing coefficient is $L^{(r)}(1)/r!$ (`trailing_eq_iteratedDeriv`). The BSD limit equals $c$ exactly when $L^{(r)}(1)/r!=c$ (`bsd_limit_iff_derivative`).
- [`limit_real2.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.lean): an entire function that agrees with a Dirichlet series with integer coefficients on $\mathrm{Re}\,s>3/2$ is conjugation-symmetric (`conj_symm_of_LSeries`). Every derivative at $1$ is then real (`iteratedDeriv_real_of_LSeries`).
- [`limit_pos.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.lean): if such an $L$ is positive on $(1,\infty)$, its trailing coefficient at $1$ has imaginary part $0$ and positive real part (`trailing_pos`).
- [`limit_real.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real.lean): the reflection lemma for derivatives of a conjugation-symmetric function.
- [`limit_lane.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_lane.lean): the five analytic lemmas exactly as they sit inside the whole proof, fired alone ([log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_lane.log), `EXIT 0`, standard axioms on all five).
- [`period_lane.lean`](solve/strongbsd/fullbsd-20261221/lemmas/period/period_lane.lean): $`\Omega_E>0`$ for every $E/\mathbb Q$ on the frozen statement's own period definition, copied verbatim, through integrability of $`1/\sqrt{\Psi_2^2}`$ at its roots and at infinity ([log](solve/strongbsd/fullbsd-20261221/lemmas/period/period_lane.log), `EXIT 0`).

### The per-rank frame

[`T46a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) proves the same frozen theorem with the leading formula taken rank by rank. Its [log](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.log) reports 11 errors at 11 named holes. It shows exactly what the formula's rationality costs at each rank:

- **Rank zero.** The regulator is exactly 1, through the empty determinant ([T46a:2021](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2021)). $L(E,1)$ is real ([T46a:2073](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2073)). What was left there, `M8a_twisted_leading_identity` (the classical statement $L(E,1)/\Omega\in\mathbb Q$), is now proved for every curve (`LC_rank0_value_den_all`, LC67a).
- **Every positive rank.** The leading coefficient equals the cofactor value $g(1)$, where $L=(s-1)^r g$ near $1$ ([T46a:2129](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2129)). It is then spoken on OpenAI's explicit independent points `RADCOM.independent` ([T46a:2138](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2138)). For an auxiliary twist $`L_D`$ with $`L_D(1)\neq0`$, the trailing coefficient of $`L\cdot L_D`$ is the trailing coefficient of $L$ times $`L_D(1)`$ ([T46a:2180](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2180)).
- **Rank one.** The Gram index closes through `pairing_eq_index_sq_mul_reg` ([T46a:2162](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2162)). What is left is `GZ_on_OAI_points_r1`, the classical Gross–Zagier formula.
- **Rank two, and rank three and up.** The Gram index closes at every rank. What is left is one twisted height identity per rank, `GZ_on_OAI_points_r2` and `GZ_on_OAI_points_r3`: $L^{(r)}(E_K,1)/r! = c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)$ with $c\in\mathbb Q$, for $K=\mathbb Q(\sqrt D)$.

### The frontier campaigns

Each frontier statement carries a forged Wilder Problem: the capability that is missing, the obstruction, the exact problem, its sub-problems and falsifiers. All three campaigns run on one rented Lean box built on the same import stack as the frozen theorem ([stack lock](solve/strongbsd/fullbsd-20261221/graph/QUESTION-LOCK-campaign-box-stack.json)). The campaign folder holds **85 kernel-checked pieces**, each a cable receipt with status `KERNEL_CHECKED`. Their full records, kernel jobs, sealed lemmas and cable receipts are in [`wilder/campaigns`](solve/strongbsd/fullbsd-20261221/wilder/campaigns).

**The frontier on 24 December (since superseded by LC67a, one kernel error).** On the main line, [OM183n](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/OM183n_fullBSD_Q.lean) has one kernel error and one open goal: the formula for every rank, as a single equation. [OM183t](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/OM183t_fullBSD_Q.lean) proves that equation from three smaller goals: the period comparison, rationality at positive rank, and the $p$-part. The curve half of the period comparison is proved in [27 theorems](solve/strongbsd/fullbsd-20261221/lemmas/period-lattice/README.md). On line S, the newest vaulted whole proof, [S5_141g](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/README.md), owes four statements, and the kernel wrote each one out on its own. They are the period anchor (a $\Gamma_0(N)$ modular symbol against the curve's real-period integral, the Manin–Drinfeld comparison), the $p$-part at the bad primes, the rank-1 Gross–Zagier–Kolyvagin twist identity, and rationality at rank $\ge2$. The period anchor has its own Wilder Problem, [WP-bsd-period-anchor-integral](solve/strongbsd/fullbsd-20261221/whole-proof/frontier/WP-bsd-period-anchor-integral.md).

| Wilder Problem | The statement it attacks | First target | Record |
|---|---|---|---|
| [Rank-two twisted height identity](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-rank2-twisted-height-identity.md) | $`L''(E_K,1)=c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)`$, $c\in\mathbb Q$, a number-field higher Gross–Zagier formula | Jared Wilder's CM curve $`E_{34}`$, as a Hecke $L$-function of $\mathbb Q(i)$ | Round 16. **15 kernel-checked pieces.** They are the rank-two twisted derivative rule and the twisted identity derived from a rational leading ratio, in two forms. They also cover arithmetic data for $`E_{34}`$ and $`E_{41}`$: generators on the curve, 2-torsion, both descents of $`E_{34}`$, conductors, the fundamental twist discriminant, the period ratio and the BSD ratio. The target statement `E34_twisted_height_identity` is written and fired, with its one input declared. |
| [Rank ≥ 3 twisted height identity](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-rank-ge3-twisted-height-identity.md) | $`L^{(r)}(E_K,1)/r!=c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)`$ | 5077a1, the smallest rank-three curve over $\mathbb Q$ | All 50 rounds run. **29 kernel-checked pieces**, carried from order three to **every order $r$**. For every $r$ and every $g$ smooth at $1$, $`\frac{d^r}{ds^r}\big[(s-1)^r g\big]_{s=1}=r!\,g(1)`$ (`r29-bridge-r-d`). For any $L$ analytic at $1$ with a zero of finite order $r$ there, and any twist $`L_D`$ with $`L_D(1)\neq0`$, the trailing coefficient of $`L\cdot L_D`$ is the trailing coefficient of $L$ times $`L_D(1)`$, and it is nonzero (`r46-lead-nonzero`, `r47-any-order`). A rational leading ratio carries to the twisted product at every order, uniformly over all twists $D$ (`r30-rankr-full`, `r36-rational-ratio`, `r39-uniform-c-b`). A zero of order three factors as $L=(s-1)^3g$ with $g$ analytic and $g(1)\neq0$ (`r44-order3-factor`, `r45-order3-lead`). The 5077a1 data is checked too: three generators on the curve, conductor $5077$ prime, and the square orders Sha can take. [Measured](#5077a1-the-rank-three-wall-measured): $c=1$ at full precision. [Ore packet](solve/strongbsd/fullbsd-20261221/wilder/campaigns/rank-ge3-twisted-height-identity/ORE-PACKET.md). |
| [Exact $p$-part of the leading term](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-padic-archimedean-leading-term.md) | $`v_p(q)=v_p\lvert\text{Ш}\rvert+v_p\prod c_\ell-2v_p\lvert E_{\mathrm{tors}}\rvert`$, exactly the valuation identity OM8 asks for at every prime | $`E_{34}`$, where Rubin's CM main conjecture holds at every $p\ge3$ | All 50 rounds run; closed by Jared Wilder at 50 of 50. **25 kernel-checked pieces**, listed [below](#e34-p-adic-regulators-and-point-counts). [Ore packet](solve/strongbsd/fullbsd-20261221/wilder/campaigns/padic-archimedean-leading-term/ORE-PACKET.md): 10 gold rows, 0 kills. |

### E34: the rank-two wall measured

The first rank-two target is $E_{34}:y^2=x^3-1156x$, the congruent-number curve whose weak BSD this repository [proves unconditionally](#how-e34-closes). PARI/GP at 60 digits measures its strong-BSD leading term ([script](solve/strongbsd/fullbsd-20261221/wilder/P1/e34_p1.gp), [output](solve/strongbsd/fullbsd-20261221/wilder/P1/e34_p1.out)):

| Quantity | Value |
|---|---|
| Conductor, discriminant, torsion | $18496$, $98867482624$, $4$ |
| Rank (bounds), generators | $2$ ($2\le r\le2$), $(-16,120)$ and $(-2,48)$ |
| Analytic rank | $2$ |
| $L''(E_{34},1)/2$ | $6.38515195486272824659540191397405441384887661923592421786219$ |
| Regulator | $7.09967518240335471222269992268930159230274433928813077805633$ |
| PARI `ellbsd` constant $c$ (BSD predicts $L^{(r)}(1)/r! = c\cdot\mathrm{Reg}\cdot\lvert\text{Ш}\rvert$) | $0.899358321446651195494537410372860957696270729104948228479004$ |
| Tamagawa product, real period $\omega_1$ | $32$, $0.449679160723325597747268705186430478848135364552474114239502$ |
| **Analytic Sha**, $L''(1)/2\,/\,(c\cdot\mathrm{Reg})$ | $\mathbf{1.00000000000000000000000000000000000000000000000000000000000}$ |

The analytic order of Sha is 1 to all 59 printed digits, and the measurement reproduces byte for byte ([re-run](solve/strongbsd/fullbsd-20261221/wilder/P1/e34_p1.rerun-20261221.out), sha256 `33e6efad1738daef…` for both files).

### 5077a1: the rank-three wall measured

The rank ≥ 3 campaign measured its first target, $E:y^2+y=x^3-7x+6$ (5077a1, conductor 5077), with PARI/GP 2.13.3 at 60 digits ([script](solve/strongbsd/fullbsd-20261221/wilder/campaigns/rank-ge3-twisted-height-identity/p1.gp), [output](solve/strongbsd/fullbsd-20261221/wilder/campaigns/rank-ge3-twisted-height-identity/p1.out)):

| Quantity | Value |
|---|---|
| Generators | $(0,2)$, $(1,0)$, $(2,0)$ |
| $L'''(E,1)/3!$ | $1.73184990011930068979197508506015284495439272927616821328741$ |
| Real period $\Omega$ | $4.15168798308693304988417568350728629977162825656977610519374$ |
| Regulator | $0.417143558758383969817119544618093396749810106098498386724737$ |
| Tamagawa product, torsion | $1$, $1$ |
| **$L'''(E,1)/3!\,/\,(\Omega\cdot\mathrm{Reg})$** | $\mathbf{1.00000000000000000000000000000000000000000000000000000000000}$ |

So $L'''(E,1)/3! = \Omega\cdot\mathrm{Reg}$ at full working precision, which is the strong-BSD prediction with $\lvert\text{Ш}\rvert=1$. Over $K=\mathbb Q(\sqrt D)$ for $D=-3,-4,-7,-40,-47$, the twisted quotient $L'''(E_K,1)/3!\,/\,(\Omega\cdot\mathrm{Reg}\cdot L(E^D,1))$ is the same rational $c=1$ at every one of those $D$. That is the twist decoupling of the per-rank frame, measured on the curve the rank-three identity has to be proved for.

### E34 p-adic regulators and point counts

The $p$-part campaign measured the $p$-adic regulator of $`E_{34}`$ at every good ordinary prime $5\le p<100$ with PARI/GP 2.13.3 ([output](solve/strongbsd/fullbsd-20261221/wilder/campaigns/padic-archimedean-leading-term/p1.out)). These are the primes $p\equiv1\pmod 4$, because $`E_{34}`$ has CM by $\mathbb Z[i]$, other than the bad prime $17$:

| $p$ | 5 | 13 | 29 | 37 | 41 | 53 | 61 | 73 | 89 | 97 |
|---|---|---|---|---|---|---|---|---|---|---|
| $v_p$ of the $p$-adic regulator | 2 | 2 | 2 | 2 | 2 | 2 | 3 | 2 | 2 | 2 |

The $p$-adic regulator is nonzero at all ten primes. The leading $p$-adic digits of each measured value are kernel-checked ([digit certificate](solve/strongbsd/fullbsd-20261221/wilder/campaigns/e34-regp-digit-cert.cable.json)). Nonvanishing of $`\mathrm{Reg}_p`$ is the input that Schneider and Perrin-Riou's $p$-adic BSD needs at rank two, and it is open in general. On $`E_{34}`$ it now stands measured at every prime the Wilder Problem names.

The campaign's 25 kernel-checked pieces lay the arithmetic of $E_{34}$ under that measurement, each with its cable receipt in [`wilder/campaigns`](solve/strongbsd/fullbsd-20261221/wilder/campaigns):

- **Ordinary at every prime $p\equiv1\pmod4$, for all such primes at once.** For every prime $p\equiv1\pmod4$ other than $17$, $`a_p(E_{34})\neq0`$ (`e34-ord-general`) and $`a_p\equiv2\pmod4`$ (`e34-ap-2mod4`). For every prime $p\equiv3\pmod4$, every curve $y^2=x^3-Ax$ has exactly $p$ affine points mod $p$, so $`E_{34}`$ is supersingular there with $`a_p=0`$ (`e34-cm-supersingular-count`, `e34-ap-zero-ss`). For every odd prime $p\neq17$, $`4\mid\lvert E_{34}(\mathbb F_p)\rvert`$ (`e34-four-divides-Np-all`).
- **Point counts at every ordinary prime below 100.** The counts at $p=5,13$ and $37,41$ are checked in pairs, and $53,61,73$ singly. At $89$ and $97$ they are checked as character sums. For example, $`E_{34}`$ has 67 affine points mod 53, 71 mod 61 and 67 mod 73, so $`a_{53}=-14`$, $`a_{61}=-10`$ and $`a_{73}=6`$ ([check script](solve/strongbsd/fullbsd-20261221/tools/ap_ordinary.py)). $`E_{34}`$ is non-anomalous at all ten primes (`e34-nonanomalous-ord`).
- **The global data.** The discriminant is $2^{12}\cdot17^6$ (`e34-disc`), and the 2-torsion is checked (`e34-two-torsion`). The generators are nonsingular. The doublings $`2P_1`$ and $`2P_2`$ and the sum $`P_1+P_2`$ are computed exactly on the curve.
- **The shape of the $p$-part.** Rubin and Perrin-Riou's $p$-adic leading-term formula, together with the $p$-adic/archimedean comparison, gives exactly the valuation identity of the open statement at $p$ (`e34-P2-comparison-shape`).


### The obligation graph

![Obligation graph of fullBSD_Q](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.png)

The graph draws every obligation under `fullBSD_Q`, coloured by who closed it, and each closed box names its Lean declaration and its kernel receipt. The vaulted build has 53 nodes and 55 edges, and 28 of the obligations are closed by a kernel receipt. Its rule is that a box is closed only by a declaration with no `sorry` and a standard-axiom receipt. [Interactive graph](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.html) · [SVG](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.svg) · [obligations.json](solve/strongbsd/fullbsd-20261221/graph/obligations.json) · [builder](solve/strongbsd/fullbsd-20261221/graph/build_graph.py) · [graph notes](solve/strongbsd/fullbsd-20261221/graph/README.md)

**The whole record.** [`SHOTLOG.md`](solve/strongbsd/fullbsd-20261221/SHOTLOG.md) narrates every shot, from the 12-11 freeze through the restart series RS1–RS55. The OM series of 12-22 is in [`whole-proof/one-error`](solve/strongbsd/fullbsd-20261221/whole-proof/one-error), and the restart's milestone shots are in [`whole-proof/restart`](solve/strongbsd/fullbsd-20261221/whole-proof/restart). The archives are complete:
- [`all-shots-20261221.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261221.tar.gz) holds all 287 whole-theorem files of 2026-12-21 up to RS20, every kernel log, the shot archive, the Obligation Master's inbox and the graph tooling.
- [`all-shots-20261222.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261222.tar.gz) holds RS21 to RS55.
- [`all-shots-20261222-om.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261222-om.tar.gz) holds RS56 onward and the OM series.

The [fire tools](solve/strongbsd/fullbsd-20261221/tools) are `shot.py`, `om_fire.sh`, `fire.sh`, `fire_gate.py`, `fire_campaign.sh`, the lane firers, the close-rate counter and the campaign stack builder.

**The earlier route (2026-12-10 to 12-12).** Before OpenAI's general weak-BSD proof, this program attacked conjuncts ② and ③ directly. That route produced 608 whole-theorem generations, and the best of them, `TB15_285R1_fullBSD_Q.lean`, is 2,386 lines with no `sorry` and five kernel errors. It is archived in full: [source](solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.lean) · [608-generation archive](solve/strongbsd/fullbsd-20261212) · [state record](solve/strongbsd/fullbsd-20261212/STATE.md) · [Tower](solve/strongbsd/tower/Tower.lean) · [cohomology and Kummer modules](solve/strongbsd/sha).

## Curve-specific weak BSD

For an elliptic curve $E$ over $\mathbb Q$, the formal weak-BSD result establishes meromorphic continuation of the Hasse–Weil $L$-function and

$$
\boxed{\mathrm{ord}_{s=1}\,L(E,s)=\mathrm{rank}\,E(\mathbb Q).}
$$

The repository records **21 unconditional curve-specific closures** across analytic ranks zero, one and two. The rank-two closures for $`E_{41}`$ and $`E_{137}`$ are dated 2026-12-02 in the [disclosure](DISCLOSURE-2026-12-02.md), seventeen days before OpenAI released its general weak-BSD proof over $\mathbb Q$ (Lean, 2026-12-19). The closure for $`E_{34}`$ and the fresh kernel replays for $n=137, 257, 313$ are dated 2026-12-03 ([E34 package](evidence/bsd-e34-full-close-20261203), [replay record](stage2/2026-12-03/PASS6_FRESH_KERNEL_REPLAYS.md)). These proofs are separate and explicit: each one computes its own central zero and its own second-derivative certificate. Every curve has a source-and-receipt entry in the [complete proof register](docs/CURVE_RECEIPTS.md).

| Status | Curves and statements | What is proved |
|---|---|---|
| **Closed: unconditional weak BSD (21 curves)** | Rank two: $`E_n`$ for $n = 34, 41, 137, 257, 313, 353$. Rank one: $n = 5, 13, 29, 37, 53, 61$. Rank zero: four curves in 32a, four curves in 36a, and $`E_3`$. | FormalConjectures' own `WeakBSD` statement for each curve, with standard axioms only. |
| **Exact algebraic rank** | Rank two: $n = 457, 761$. Rank zero: $n = 11, 19, 43, 59, 67$. | Exact Mordell–Weil rank in Lean, and Farey central-value certificates for 457 and 761. The `E457Final` and `E761Final` assemblies stopped on import errors, which the [Dec 4 inventory](evidence/bsd-native-cusp-strike-20261204/CLAUDE_DEC4_DELTA.json) records. |
| **Reduction gate: $`E_{2605}`$** | $`E_{2605}: y^2 = x^3 - 2605^2x`$ and its base change to $K = \mathbb Q(\sqrt{-31})$ | Unconditional $`\mathrm{rank}\,E_{2605}(K) \ge 3`$. Global $L$-function factorization $L(E/K,s) = L(E,s)\,L(E^{(-31)},s)$ at every prime. A bundled weight-two cusp form of level $217152800$. Real cusp descent. The $\Delta=-31$ CM class field. Unramified Kummer detection. Algebraic descent of the level-32 map at the CM inputs. The proved equivalence $`\mathrm{deriv}\,L\,1 = 0 \iff \mathrm{WeakBSD}(E_{2605})`$. The next step is the vanishing $\mathrm{deriv}\,L\,1 = 0$, through Gross–Zagier and Kolyvagin. |

The final declaration of every curve theorem, and every package endpoint, has a transitive axiom report that lists only `propext`, `Classical.choice` and `Quot.sound`. None of them depends on `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`, so no `native_decide` appears anywhere in their dependency cones. Development receipts also print superseded variants; for example, the E5 output lists `E5_weakBSD_B2` beside the clean final `E5_weakBSD`. Those variants are kept as history and are not counted.

### Analytic rank two

For the congruent-number family $`E_n:y^2=x^3-n^2x`$, six final Lean theorems prove that the analytic rank and the algebraic rank are both exactly two. Each one proves central vanishing from an exact character-twisted boundary sum of modular periods. It proves $`L'(E_n,1)=0`$ from the functional equation, and $`L''(E_n,1)\neq0`$ from a kernel-checked lower bound on a log-squared Mellin moment. It joins these to a Lean Mordell–Weil proof that the rank is exactly two.

| $n$ | Final theorem | Central zero | Second-derivative certificate | Lean proof | Original compiler receipt |
|---:|---|---|---|---|---|
| **34** | `E34Cert.actual_E34_weakBSD` | 136-term $\chi_{136}$ boundary sum | 300 coefficients, 22 nodes, 21 signed panels, lower bound $6821/100$ | [E34FullClose.lean](evidence/bsd-e34-full-close-20261203/E34FullClose.lean) | [Final replay](evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) |
| **41** | `E41_weakBSD_final` | 41-term $\chi_{41}$ boundary sum | 300-coefficient head, lower bound $100$ | [E41Final6.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Axiom report](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) |
| **137** | `E137_weakBSD_final` | 137-term $\chi_{137}$ boundary sum | 1,099-coefficient head, lower bound $400$ | [E137Final_c.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Compilation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) |
| **257** | `E257_weakBSD_final` | 257-term $\chi_{257}$ boundary sum | 2,099-coefficient head, lower bound $900$ | [E257Final.lean](solve/gapiso/rank2final/E257Final.lean) | [Compilation](solve/gapiso/rank2final/E257Final.log) |
| **313** | `E313_weakBSD_final` | 313-term $\chi_{313}$ boundary sum | 2,599-coefficient head, lower bound $1000$ | [E313Final.lean](solve/gapiso/rank2final/E313Final.lean) | [Compilation](solve/gapiso/rank2final/E313Final.log) |
| **353** | `E353_weakBSD_final` | 353-term $\chi_{353}$ boundary sum | 3,499-coefficient head, lower bound $500$ | [E353Final.lean](solve/gapiso/rank2final/E353Final.lean) | [Compilation](solve/gapiso/rank2final/E353Final.log) |

For $n = 41, 137, 257, 313, 353$, the certificate is `logsq_pos_of_cert` in each curve's bridge module (for example [E257Bridge.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/bridgefam/E257Bridge.lean)). It bounds the first $K$ terms of $`\int_1^\infty(\log t)^2F(t)\,dt`$ from below by the stated constant. It then bounds the remaining tail by $\frac{4}{c^3(K+1)}\,e^{-c(K+1)}\,(1-e^{-c})^{-1}$, using $`|a_k|\le(k+1)^2`$ with $c = 2\pi/\sqrt{32n^2}$. The kernel checks that the tail is smaller than the head bound. The central sums run over the twisted Farey boundary of $`f_{32}=\eta(4z)^2\eta(8z)^2`$ on $`\Gamma_0(32)`$.

### How E34 closes

The proof for $E_{34}: y^2 = x^3 - 1156x$ is the most self-contained rank-two closure in the repository. It is split across the [central-strike package](evidence/bsd-e34-central-strike-20261203) (5 modules, 17 audited endpoints) and the [full-close package](evidence/bsd-e34-full-close-20261203) (80 modules, 115 audited endpoints). The same curve is now the first target of the rank-two strong-BSD identity, and its leading term is [measured above](#e34-the-rank-two-wall-measured).

- **No Tunnell or Waldspurger theorem is assumed.** The central value $`L(E_{34},1)=0`$ is proved exactly. `E34FareyLink.quadraticCharacter136_boundary_sum_vanishes` shows that the 136-term sum $`\sum_{a=0}^{135}\chi_{136}(a)\,(B(a/136)-B_\infty)`$ vanishes for every period function $B$ satisfying the period law. The input is the certified conductor-136 complex Farey data. `E34Central.actual_E34_central_zero` turns this into `actualE34AnalyticL 1 = 0`.
- **$L'(E_{34},1)=0$ is proved, not assumed.** `E34Fricke.W_fricke` proves the explicit conductor-136 Fricke transformation $W(-1/(136^2z)) = -(136z)^2\,W(z)$ by a quarter-shift permutation argument. `E34Fricke.completed_FE` gives the completed functional equation $\Lambda(s)=\Lambda(2-s)$. `E34Fricke.completed_deriv_zero` gives the vanishing first derivative, and `E34Lower.analytic_rank_ge_two` concludes analytic order at least two.
- **$L''(E_{34},1)\neq0$ comes from a kernel-checked certificate.** `E34Cert.certified_second_moment` proves the certified **lower** bound
  $$
  \frac{6821}{100}\;\le\;\int_1^\infty(\log t)^2\,f(t)\,dt .
  $$
  The 21 signed panels cover $[1,150]$. Their cumulative lower bound turns positive on the panel $[20,25]$, and the three panels on $[75,150]$ are each $\ge 0$. On $[150,\infty)$ the kernel proves $q(C,150)\le 49/50000<1/1000$ (`E34Cert.nodeq21`). First-coefficient domination then makes the integrand positive there (`E34Cert.far_positive` and `tail_nonneg` in `AssemblyCore.lean`). The 300 native Hasse–Weil coefficients, zeros included, are verified inside the kernel across 30 `TableShard` modules (`fast_correct`, `table_correct`, `actual_table`). `PanelCore` supplies exact exponential and logarithm enclosures with a signed positive and negative rational split and a certified quadratic tail. The proved statement is the lower bound.
- **The theorem is about the true $L$-function.** `WeakBSD` asserts that *some* continuation $L$ has the right order. `E34Cert.actual_E34_analytic_order_two` pins that existential $L$ to `E34Local2.actualE34AnalyticL` through `hasMeromorphicContinuation.unique`. It proves `analyticOrderAt actualE34AnalyticL 1 = 2`, and `actual_E34_second_derivative_nonzero` proves `iteratedDeriv 2 actualE34AnalyticL 1 ≠ 0`.
- **Kernel decisions only.** Finite checks use `decide` and `decide +kernel`, with 223 `decide +kernel` calls in the full-close modules. There is no `native_decide`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` in the transitive cone. [Exact certificate](evidence/bsd-e34-full-close-20261203/certificate.json) · [Original build](evidence/bsd-e34-full-close-20261203/receipts/fullclose.log) · [Manifest](evidence/bsd-e34-full-close-20261203/MANIFEST.json).

### Analytic rank one

| Curve parameter $n$ | Theorem(s) | Proof and receipt |
|---:|---|---|
| **5** | `E5_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) |
| **13** | `E13_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean.out) |
| **29, 37** | `E29_weakBSD`, `E37_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937_result.log) |
| **53, 61** | `E53_weakBSD`, `E61_weakBSD` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361_result.log) |

The E5 formalization includes the modular and analytic machinery, theta identities, Mellin transforms, algebraic-rank arguments and an exact first-moment certificate in a 14,107-line Lean development.

### Analytic rank zero

Two full isogeny classes and a separate congruent-number curve contribute nine further curves.

| Curves | Formal result | Proof and receipt |
|---|---|---|
| Four curves in **32a** | `W32_weakBSD`, `E32_weakBSD`, `W33_weakBSD`, `W34_weakBSD` | [Proof register](docs/CURVE_RECEIPTS.md) · [32a1 compiler output](oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.out) |
| Four curves in **36a** | `class36_weakBSD` (four-curve conjunction) | [Class proof](oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) · [Compiler output](docs/receipts/36a/class36_close2.log) |
| $E_3:y^2=x^3-9x$ | `E9_weakBSD_v4` | [Lean source](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.lean) · [Compiler output](oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.log) |

The [curve register](docs/CURVE_RECEIPTS.md) links all four individual 32a proofs, the independent C27/C36 developments, and the complete 36a evidence without double-counting curves.

## General theorems

The curve closures sit inside a wider library of formal statements. Many of them are stated for whole classes of curves rather than single examples.

| Proof engine | Scope |
|---|---|
| **Arbitrary-rank descent** | `weakBSD_rank_of_descent` turns analytic order, full rational 2-torsion and an exact descent quotient bound into weak BSD for arbitrary rank. |
| **Rank-two bridge** | `weakBSD_rank_two_of_bridge_descent` connects central vanishing, second-derivative nonvanishing and algebraic descent to exact rank two. |
| **Modularity and transfer** | `weakBSD_of_cuspForm`, `weakBSD_transfer`, `weakBSD_E32_of_minimal` and isogeny-class transfer principles. |
| **Universal reduction** | `Rat_weakBSD_of_modularity1_rank` reduces weak BSD for general elliptic curves over $\mathbb Q$ to its stated period-one modularity and rank-equality inputs. [Proof source](solve/gapiso/whole/FullProofS105.lean). |
| **Exact rank** | Algebraic rank-two proofs for $n=34,41,137,257,313,353,457,761$, and additional rank-zero congruent-number cases $n=11,19,43,59,67$. |
| **A defect in a pinned modularity specification** | `fc_modularity_false` proves that the `modularityConjecture` statement in the pinned FormalConjectures commit, as formalized with $q_N$ coefficients, is false for **every** elliptic curve over $\mathbb Q$. `fc_eigen_false` (level $N\ge2$) and `fc_level_one_false` show that its normalized eigenform cannot exist. `fc_route_collapses` shows that any proof routed through it would be vacuous. The corrected period-one formulation is the input of `Rat_weakBSD_of_modularity1_rank`. [Source](solve/gapiso/whole/FullProofS105.lean). |

[Selected theorem signatures](docs/SELECTED_THEOREMS.md) · [Universal weak-BSD development](solve/gapiso/whole) · [Full mathematical atlas](docs/RESEARCH_ATLAS.md)

## Exact analytic certificates

The rank-two approach combines weight-two modular forms, eta products, theta identities, quadratic twists, rational-cusp sums, integer linear algebra, Mellin integrals and 2-descent. The analytic-rank certificates are exact objects. Numerical experiments are recorded separately.

For the 48-coset modular-symbol calculation on $\Gamma_0(32)$, the **48 × 96 integer relation matrix** has rank 39 and 39 unit Smith factors. Thus

$$
\mathbb Z^{48}/\mathrm{im}(A)\cong\mathbb Z^9.
$$

| Computation | Recorded agreement | Evidence |
|---|---:|---|
| Prime-family Farey certificate versus PARI rank-two results | **37/37** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweep_run.log) |
| Odd squarefree curves below 1000, certificate versus PARI rank classification | **403/403** | [Original sweep](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/sweepK_run.log) |
| Rank-zero obstruction against Tunnell expressions | **62/62** | [Original computation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41/tunnell400.log) |
| $E_{34}$ analytic Sha from the strong-BSD leading term | **1 to 59 digits** | [PARI output](solve/strongbsd/fullbsd-20261221/wilder/P1/e34_p1.out) |

The formal certificates, coefficient identities and original experiment code are preserved in [Farey arithmetic](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/farey41), the [theta-series formalization](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/F32Theta.lean) and the [exact arithmetic ledger](stage2/2026-12-02/PASS4_LEDGER_AND_NOVELTY.md).

## Mathematical library

The program has produced a large body of formal arithmetic geometry, algebraic number theory and analysis that stands on its own, apart from the final BSD targets. The classical identities below are credited to their discoverers. The formal proofs are this program's contribution, and most are built from first principles without assuming the classical theorem that normally supplies them.

### Eta quotients, Ramanujan and the level-32 primitive

[`bsd-e2605-eta-arithmetic-map`](evidence/bsd-e2605-eta-arithmetic-map-20261205): 13 modules, 33 endpoints.

- **Ramanujan's derivative identity** $\theta E_4 = (E_2E_4 - E_6)/3$, proved from scratch, including the cusp-limit argument (`BSDArith.serre4`).
- **The exact level-two Hauptmodul** $h = \Delta(z)/\Delta(2z)$, with
  $$
  j(z) = \frac{(h+256)^3}{h^2},\qquad j(2z) = \frac{(h+16)^3}{h},
  $$
  and the algebraicity transfer `BSDArith.h_algebraic`.
- **An exact differential identity** for $B = E_2(z) - 2E_2(2z)$:
  $$
  B^{12}\,h^3 = g_2^{12}\,(h+64)^6 ,
  $$
  with the exceptional values $h=-16$ and $h=8$ discharged (`BSDArith.B_twelve`). Here $`g_2(z)=\eta(z)^2\eta(2z)^2`$, the weight-2 eta product (`f32_eq_g2`), so $`g_2^{12}=\Delta(z)\Delta(2z)`$; it is not the Weierstrass invariant.
- **Explicit eta-quotient coordinates** $(X_r, Y_c)$ on $y^2 = x^3 - x$, matched globally to the elliptic primitive $a\cdot G(z)+b$. The proof uses uniqueness for the differential system, meromorphic continuation and exclusion of lattice poles (`BSDArith.local_match`, `global_match`, `system_unique`).
- **Algebraic descent of the level-32 primitive to $\overline{\mathbb Q}$**, up to translation by 2-torsion (`BSDArith.torsion_translate_match`, `algebraic_primitive`). It is discharged at all three literal conductor-level CM inputs (`BSDArith.actual_CM_primitive`). The next step is the full character-twisted sum at the rational translates and the algebraic descent of the whole $E_{2605}$ Heegner trace.

### Native analytic continuation from cusp conditions

[`bsd-native-cusp-strike`](evidence/bsd-native-cusp-strike-20261204): 4 modules, 13 endpoints.

- **Unconditional subquadratic growth for every rational elliptic curve.** For every $E/\mathbb Q$, the native Hasse–Weil $q$-series satisfies $|F(E,z)| \le M/(\mathrm{Im}\,z)^{7/4}$ on the whole upper half-plane (`BSDNative.subquadratic_growth`). The proof uses `GapDConv1.LFc_summable` at $s=7/4$ and $x^{7/4}e^{-x}\le2$.
- **All-cusp vanishing from the slash law alone.** Given the weight-two slash law at some level $N$ (`SlashLaw E N`), the form vanishes at every cusp (`BSDNative.all_cusps_of_invariance`), with no separate decay hypothesis. This argument replaces an invalid step in the S105 attempt, which inferred $\mathrm{Im}(gz)\ge1$ from $\mathrm{Im}\,z\ge1$; that step fails for $g=S$, which sends $iy$ to $i/y$.
- **From that slash law**, the package builds an exact native `CuspForm`, equality of every Fourier coefficient with $a_n(E)$ (`BSDNative.native_coeff`), and an entire continuation agreeing with `E.LSeries` on $\mathrm{Re}(s)>3/2$ (`BSDNative.entire_of_slashLaw`). It uses no eigenform premise and no exceptional Euler correction.
- **Finite-generator reduction.** $\Gamma_0(N)$ is finitely generated, so the slash law reduces to finitely many functional identities (`BSDNative.gamma0_finite_generators`, `entire_of_generator_checks`).
- The scoped inventory [`CLAUDE_DEC4_DELTA.json`](evidence/bsd-native-cusp-strike-20261204/CLAUDE_DEC4_DELTA.json) preserves every run: the universal frames `FullProofS99`–`S105` and `CowboyFrameR3`–`R20` (each listing `sorryAx` on `Rat_weakBSD_whole`), the clean `CowboyPieces2b` and `CowboyPieces3b`, the `E457Final`/`E761Final` import errors, and the standard-axiom receipts for the four modularity-specification defect theorems.

### Native quadratic base change over $\mathbb Q(\sqrt{-31})$

[`bsd-cm31-native-euler`](evidence/bsd-cm31-native-euler-20261204) (7 modules, 17 endpoints) · [`bsd-cm31-all-good-primes`](evidence/bsd-cm31-all-good-primes-20261204) (14 modules, 36 endpoints) · [`bsd-cm31-global-product`](evidence/bsd-cm31-global-product-20261204) (21 modules, 61 endpoints).

- **Jacobi sums of lifted characters, without Davenport–Hasse.** `BSDLift.jacobi_lift` proves $J_{\mathrm{lift}} = -J^2$ for norm-lifted characters over a quadratic extension $F(\sqrt d)$, for a nontrivial character and a nonsquare $d$ in odd characteristic. The proof uses complementary square fibres, two explicit coordinate bijections and finite sums.
- **Point counts over quadratic extensions.** `BSDLift.quadratic_point_count` proves
  $$
  \#E(\mathbb F_{q^2}) = (q+1)^2 - (q+1-\#E(\mathbb F_q))^2
  $$
  for $y^2=x^3-n^2x$, every odd finite field and every $n\neq0$, in both the ordinary and supersingular cases.
- **Residue fields at every finite place of every number field.** `BSDLift.residueEquiv` gives the canonical ring equivalence $(\mathcal O_K/v) \simeq \mathrm{ResidueField}(\mathcal O_{K,v})$ between the quotient and the completion's residue field.
- **Good-reduction Euler polynomials at residue characteristic 3.** The short-Weierstrass change-of-model, counting and polynomial lemmas (`BSDExcept.integral_change_short`, `card_point_minimal_short`, `short_good_poly`, `degreeOne_short`) remove the usual $p\ge5$ restriction.
- **No multiplicative reduction for these CM curves.** `BSDExcept.no_mult_cm` rules out multiplicative reduction for $y^2=x^3-n^2x$ directly from $c_4^3 = 1728\,\Delta$.
- **A global product with zero exceptions.** `BSDExcept.native_global_LFunction` proves `EK.LFunction = E.LFunction * Et.LFunction`, a Dirichlet convolution of the actual Mathlib arithmetic functions, at **every** prime, including the bad and ramified set $`\{2,3,5,31,521\}`$. `BSDExcept.native_global_LSeries` gives the product of $L$-series on $\mathrm{Re}(s)>3/2$.
- **Both continuations discharged.** `BSDExcept.true_native_product_gate` discharges both analytic continuations and the nonzero central value $L(E_{80755},1)\neq0$ of the twist.
- **The rank gate.** `BSDExcept.true_native_rank3_gate` proves, unconditionally, $3 \le$ `Module.finrank ℤ EK.toAffine.Point`. It also builds an actual continuation $L$ of $`L(E_{2605}/K,s)`$ with $L(1)=0$, and proves $`\mathrm{deriv}\,L\,1=0 \iff \mathrm{WeakBSD}(E_{2605})`$.

### Complex multiplication and the $\Delta=-31$ class field

[`bsd-cm31-algebraic-models`](evidence/bsd-cm31-algebraic-models-20261204) (8 modules, 26 endpoints) · [`bsd-cm31-integral-j`](evidence/bsd-cm31-integral-j-20261205) (3 modules, 10 endpoints) · [`bsd-cm31-exact-class-field`](evidence/bsd-cm31-exact-class-field-20261205) (9 modules, 29 endpoints).

- **Nonzero discriminant for an arbitrary period lattice.** The Weierstrass ℘ function is surjective, by Liouville (`BSDCM.wp_surj`). The cubic has no double root, by uniqueness for the elliptic ODE (`BSDCM.no_double_root`). Hence the discriminant is nonzero (`BSDCM.disc_ne`).
- **The classical degree-2 modular polynomial**, $\Phi_2(j(L), j(2L)) = 0$, is proved from scratch on true complex Weierstrass invariants (`BSDCM.Phi_two`), with no modular-polynomial premise.
- **Algebraicity from an odd cycle.** Any triangle of complex $j$-values satisfying $`\Phi_2`$ is algebraic. A transcendental value would embed $\mathbb Q[X]$; specializing the integral closure at $X=0$ forces both neighbours to $54000$, contradicting $`\Phi_2(54000,54000)\neq0`$ (`BSDCM.triangle_algebraic`).
- **Integrality.** A multiplication-matrix cubic norm identity (`CubicNorm`) and a degree-40 elimination polynomial whose factorization is verified by Lean `ring` (`CMAnnihilator`) give a monic degree-13 polynomial $P_{\mathrm{cm}}\in\mathbb Z[X]$ that annihilates the three actual CM $j$-values. Hence each value is `IsIntegral ℤ` (`BSDCM.actual_CM_integral`, `Pcm_degree`).
- **The exact class polynomial and field.** The three literal conductor-level CM lattice invariants have the irreducible minimal polynomial
  $$
  X^3 + 39491307\,X^2 - 58682638134\,X + 1566028350940383,
  $$
  the classical Hilbert class polynomial of discriminant $-31$ (`BSDClass.actual_minpoly`). The chain runs as follows. An Eisenstein $q$-series comes from genuine lattice sums, with a rational geometric tail bound (`PrincipalQ`, `PrincipalBound`). The principal root is isolated below $-4000000$ (`PrincipalRoot`). Membership is propagated while the large third neighbour is excluded (`Neighbor`). An explicit change of basis reaches all three literal conductor-level lattices (`ActualClass`). Irreducibility is proved mod 2 (`CubicField`). The Vandermonde square is $-31\cdot3503434660075044981^2$ (`ExactField.V_square`). The generated field is $`\mathbb Q(j_0,\sqrt{-31})`$, of degree exactly six (`DegreeSix`, `BSDClass.exact_source_field`). The next step is the class-field reciprocity action on the $`E_{2605}`$ target CM images.

### The $E_{2605}$ modular parametrization and real cusp descent

[`bsd-e2605-modular-param`](evidence/bsd-e2605-modular-param-20261204) (10 modules, 26 endpoints) · [`bsd-e2605-real-cusp-descent`](evidence/bsd-e2605-real-cusp-descent-20261204) (9 modules, 30 endpoints).

- **An actual bundled cusp form.** `BSDTwist.cusp2605` is a `CuspForm (Gamma0 217152800) 2`, where $217152800 = 32\cdot2605^2$. Its coefficients equal the native Hasse–Weil coefficients of $E_{2605}$ for every $n$ (`cusp_coeff`), and its Mathlib $L$-function is an analytic continuation (`cusp_continuation`). The level is an upper level; minimality and newness are separate statements.
- **An affine period law** on $`\Gamma_0(2)`$, transported to $`\Gamma_0(32)`$ and then to $`\Gamma_0(217152800)`$. It is proved by Euclidean descent, with exact multiplier $i^k$ and translation in $\mathbb Z[i]P$ (`GaussianPeriods`, `BasePeriods`, `TwistedPeriods`).
- **A nonconstant modular point map.** `BSDTwist.normalized_nonconstant_map` gives one nonzero normalization for the full $\Gamma_0(217152800)$-invariant complex elliptic point map, proves it nonconstant, and carries the Hecke-7 point trace.
- **Real structure.** A nonzero real period scale exists (`BSDReal.exists_real_scale`). Explicit determinant-one matrices with lower-left entry divisible by $217152800$ certify that complex conjugation fixes CM point 0 and exchanges points 1 and 2 (`CMConjMatrices`). The CM trace and principal CM point have unique real lifts (`RealDescent`).
- **Charts at every cusp.** A holomorphic elliptic logarithm and meromorphic $(X,Y)$ exist at every $\mathrm{SL}_2(\mathbb Z)$-translated rational cusp, with an exact point-map identity (`CuspPrimitiveCore`, `AllCuspPrimitive`, `BSDReal.normalized_real_cusp_map`). The next step is arithmetic descent of the map to a morphism of curves over $\mathbb Q$.

### Frobenius, auxiliary primes and Kummer detection

[`bsd-absolute-frobenius-local`](evidence/bsd-absolute-frobenius-local-20261204) (10 modules, 23 endpoints) · [`bsd-auxiliary-prime-full-vector`](evidence/bsd-auxiliary-prime-full-vector-20261204) (10 modules, 23 endpoints).

- **Absolute arithmetic Frobenius for arbitrary Galois extensions.** For every Galois extension $L/\mathbb Q$, possibly infinite, and every prime $P$ of $\mathcal O_L$, `BSDAbsolute.absolute_arithmetic_frobenius` produces an automorphism satisfying all Frobenius congruences at once. The proof uses compactness of the Krull topology and the finite intersection property, with no chosen lifts and no compatibility hypothesis.
- **Prescribed lifts and the residue field.** A prescribed unramified finite Frobenius lifts (`AbsolutePrescribed`). The residue field $\mathcal O_L/P$ is algebraically closed (`BSDAbsolute.residue_algClosed`), with exact localized Frobenius power identities (`BSDAbsolute.localized_frobenius`).
- **$p\equiv11$ (mod 12) read from $`E_{2605}[3]`$.** The 3-torsion coordinates $(x,y)$ and $(-x,iy)$, together with the two $x^2$ branches, produce $i$ and $`\zeta_3`$ directly (`BSDCyclo.torsion_controls_i`, `torsion_controls_zeta3`). Complex conjugation then forces $p\equiv3$ (mod 4) and $p\equiv2$ (mod 3), with **no Weil pairing and no Chebotarev** (`TorsionCyclo`, `CycloFrob`).
- **Full-vector Kummer detection for any independent pair.** For any pair of rational points whose mod-3 Kummer classes are independent, there are arbitrarily large primes $p > 2605$ at which one cocycle is nonzero and the other vanishes on the full vector. Both cocycles vanish on the entire inertia subgroup (`BSDCyclo.E2605_any_independent_pair_aux_prime`, `InertiaBridge`, `BSDCyclo.E2605_any_pair_unramified_full_detection`). The next step is the global reciprocity and Selmer bound.

### Earlier foundations

| Area | Mathematical results | Sources |
|---|---|---|
| **Elliptic $L$-functions** | Local and global Euler factors, coefficient multiplicativity and recurrences, $\lvert a_n\rvert\le n^2$, convergence and meromorphic-order arguments. | [Strong-BSD tower](solve/strongbsd/tower/Tower.lean) · [Analytic releases](docs/FOUNDATIONAL_RELEASES.md) |
| **Canonical heights and regulators** | Exact Néron–Tate polarization, parallelogram law, Northcott finiteness, height transport, nondegeneracy and $\mathrm{Reg}(E)\ne0$. | [Tower](solve/strongbsd/tower/Tower.lean) · [Height formalizations](docs/FOUNDATIONAL_RELEASES.md) |
| **Real elliptic periods** | Integrability for the real-period differential and nonvanishing of $\Omega_E$. | [Source and receipt](solve/strongbsd/tower/Tower.lean) · [Tower log](solve/strongbsd/tower/Tower.log) |
| **Galois cohomology and Kummer theory** | Continuous degree-one cohomology, cocycle classes, torsion lifts, point-halving, Galois orbits and descent. | [Five Sha modules](solve/strongbsd/sha) · [Receipt index](docs/receipt-index/DIRECT_RELEASES.md) |
| **Elliptic divisibility and scalar multiplication** | Division polynomials, universal multiplication laws and elliptic divisibility sequences used in the descent infrastructure. | [Source provenance and extraction](docs/FIFTH_PASS_2026-12-12.md) |
| **Complex multiplication** | Exact order seven of the ideal class of $(2,\omega)$ for $\omega^2-\omega+18=0$. | [CM−71 arithmetic](docs/FOUNDATIONAL_RELEASES.md) |
| **Rankin–Selberg and symmetric square** | Local factors, global Dirichlet-convolution identities and the Tate-prime half-residue development. | [Foundational register](docs/FOUNDATIONAL_RELEASES.md) |
| **Congruent-number arithmetic** | A general 2-adic doubling law, an infinite-order criterion for $(-4,6)$ on $y^2=x^3-25x$, and a finitely generated abelian-group descent bound. | [Valuation and descent mathematics](docs/CONGRUENT_NUMBER_VALUATION_RESEARCH.md) |

**Selected exact identities**

$$
(2,\omega)^7=(\omega+10),\qquad \omega^2-\omega+18=0
$$

$$
L(E/\mathbb Q(\sqrt{-31}),s)=L(E/\mathbb Q,s)\,L(E^{(-31)}/\mathbb Q,s)
$$

$$
\theta E_4=\frac{E_2E_4-E_6}{3},\qquad j(z)=\frac{(h+256)^3}{h^2},\qquad B^{12}h^3=g_2^{12}(h+64)^6
$$

[Sixteen theorem signatures in Lean](docs/SELECTED_THEOREMS.md) · [Earlier formal releases](docs/FOUNDATIONAL_RELEASES.md) · [Complete release-level receipt index](docs/receipt-index/DIRECT_RELEASES.md)

## Research packages

Every package contains its Lean sources, a per-module compiler log with transitive `#print axioms` output, a replay script, and SHA-256 manifests. "Endpoints" counts the distinct declarations with an axiom receipt in the package logs. Every one of those receipts lists only `propext`, `Classical.choice` and `Quot.sound`. Across the wider historical estate, work outside BSD included, the 2 December inventory counted 11,432 standard-axiom receipt names; this repository's own count is the 1,495 distinct theorems at the top ([historical theorem index](docs/receipt-index/README.md)).

| Package | Modules | Endpoints | Headline theorem | Next step |
|---|---:|---:|---|---|
| [`bsd-e34-central-strike-20261203`](evidence/bsd-e34-central-strike-20261203) | 5 | 17 | `E34Lower.analytic_rank_ge_two` | Closed by the full-close package |
| [`bsd-e34-full-close-20261203`](evidence/bsd-e34-full-close-20261203) | 80 | 115 | `E34Cert.actual_E34_weakBSD` | Weak BSD for $`E_{34}`$ is closed; strong BSD for $`E_{34}`$ is the rank-two Wilder Problem |
| [`bsd-native-cusp-strike-20261204`](evidence/bsd-native-cusp-strike-20261204) | 4 | 13 | `BSDNative.subquadratic_growth`, `entire_of_slashLaw` | The native slash law at an explicit level |
| [`bsd-cm31-native-euler-20261204`](evidence/bsd-cm31-native-euler-20261204) | 7 | 17 | Inert local factor $(1+pX)^2$ for $p\equiv11$ (mod 372) | Extended by the all-good-primes package |
| [`bsd-cm31-all-good-primes-20261204`](evidence/bsd-cm31-all-good-primes-20261204) | 14 | 36 | `BSDLift.all_good_native`, `jacobi_lift` | Extended by the global-product package |
| [`bsd-cm31-global-product-20261204`](evidence/bsd-cm31-global-product-20261204) | 21 | 61 | `BSDExcept.native_global_LFunction`, `true_native_rank3_gate` | $\mathrm{deriv}\,L\,1 = 0$ for $E_{2605}/K$ |
| [`bsd-cm31-algebraic-models-20261204`](evidence/bsd-cm31-algebraic-models-20261204) | 8 | 26 | `BSDCM.all_actual_CM_j_algebraic`, `Phi_two` | Algebraicity of the target CM images |
| [`bsd-cm31-integral-j-20261205`](evidence/bsd-cm31-integral-j-20261205) | 3 | 10 | `BSDCM.actual_CM_integral` | Minimal class polynomial (done in the next package) |
| [`bsd-cm31-exact-class-field-20261205`](evidence/bsd-cm31-exact-class-field-20261205) | 9 | 29 | `BSDClass.actual_minpoly`, `exact_source_field` | Class-field reciprocity on the target points |
| [`bsd-e2605-modular-param-20261204`](evidence/bsd-e2605-modular-param-20261204) | 10 | 26 | `BSDTwist.cusp2605`, `normalized_nonconstant_map` | Arithmetic descent of the point map |
| [`bsd-e2605-real-cusp-descent-20261204`](evidence/bsd-e2605-real-cusp-descent-20261204) | 9 | 30 | `BSDReal.normalized_real_cusp_map` | Algebraic morphism over $\mathbb Q$ |
| [`bsd-e2605-eta-arithmetic-map-20261205`](evidence/bsd-e2605-eta-arithmetic-map-20261205) | 13 | 33 | `BSDArith.algebraic_primitive`, `actual_CM_primitive` | Descent of the full twisted Heegner trace |
| [`bsd-absolute-frobenius-local-20261204`](evidence/bsd-absolute-frobenius-local-20261204) | 10 | 23 | `BSDAbsolute.absolute_arithmetic_frobenius` | Global reciprocity and Selmer bound |
| [`bsd-auxiliary-prime-full-vector-20261204`](evidence/bsd-auxiliary-prime-full-vector-20261204) | 10 | 23 | `BSDCyclo.E2605_any_pair_unramified_full_detection` | Gross–Zagier and Kolyvagin link |
| **Total** | **203** | **459** | | |

## Proofs and reproducibility

Each completed theorem's compiler receipt records its transitive axiom dependencies, and the final outputs list only

```text
[propext, Classical.choice, Quot.sound]
```

**Pinned environments**

| Work | Lean | Mathlib | Other pins |
|---|---|---|---|
| Strong BSD, 2026-12-21 (`solve/strongbsd/fullbsd-20261221`) | `4.34.1` (openai/math `lean/` workspace) | `d13f23b7` | TauCeti `3bed7e37`; FormalConjectures definitions `3858303e` |
| Weak-BSD curves and the 14 research packages | `4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) | `0df444a360eaa60ab8c11dca51a86af692955474` | FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

**Replaying from a fresh clone.** [REPLAY.md](REPLAY.md) gives the exact openai/math commit, the Lean, Mathlib and TauCeti pins, and the one command that checks any proof file here, with what the kernel should print.

**Replaying the strong-BSD proof.** From the openai/math `lean/` workspace, the [fire script](solve/strongbsd/fullbsd-20261221/tools/fire.sh) runs

```sh
lake env lean OM5_fullBSD_Q.lean
```

and the kernel prints the one error, at the BSD formula with its six named cases, and the axiom report recorded in the [OM5 log](solve/strongbsd/fullbsd-20261221/whole-proof/one-error/OM5_fullBSD_Q.log). [`om_fire.sh`](solve/strongbsd/fullbsd-20261221/tools/om_fire.sh) fires several whole-proof files in parallel the same way. Every shot in [`whole-proof/one-error`](solve/strongbsd/fullbsd-20261221/whole-proof/one-error), every milestone in [`whole-proof/restart`](solve/strongbsd/fullbsd-20261221/whole-proof/restart) and the per-rank frame [`T46a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) replay the same way. The [lemma lanes](solve/strongbsd/fullbsd-20261221/lemmas) compile on plain Mathlib `d13f23b7`. [`full_proof_distance.py`](solve/strongbsd/fullbsd-20261221/graph/full_proof_distance.py) turns any such log into the named-hole map.

**What each research package contains.** `SOURCE_SHA256SUMS` covers the local Lean sources and launchers. `PEER_SHA256SUMS` pins the compiled peer dependencies; for the E34 packages these hashes are in `MANIFEST.json`. `REPLAY.sh` or `replay.sh` rebuilds the package in dependency order. `REPLAY.full.log` records build completion, and each module has its own `.log` with transitive `#print axioms` output. Finite checks use `decide` and `decide +kernel`; there is no `native_decide`.

**The replay boundary.** Each package's local source modules were freshly compiled against SHA-256-pinned, prebuilt peer `.olean` files. Because `#print axioms` is transitive, the axiom receipts cover the peer modules too. An auditor who wants to rebuild the peers from source should start with the direct peer imports of the E34 proof, which are hash-pinned in the [central-strike manifest](evidence/bsd-e34-central-strike-20261203/MANIFEST.json):

- `E34ActualHasseWeilAnalyticContinuation`, `E34AllHasseWeilCoeff` (native coefficients and entire continuation)
- `E34GenuineComplexFarey`, `E34Genuine136BirchTwist` (conductor-136 Farey data and Birch twist)
- `E34ExactAlgebraicAnalyticCurveBridge` (model bridge to the algebraic rank-two theorem)
- `FrozenR2Fam`, `FearlessMomentClose` (eta, cusp-boundary and moment infrastructure)

The tower can be invoked in the corresponding pinned workspace with:

```sh
lake env lean solve/strongbsd/tower/Tower.lean
```

| Read next | What it contains |
|---|---|
| [Strong-BSD whole proof, 2026-12-21](solve/strongbsd/fullbsd-20261221) | The frozen statement, the one-error proof and both earlier proof frames with kernel logs, the lemma files, the obligation graph, the Wilder Problems, the live campaign records and the full day's archive |
| [Curve proofs and receipts](docs/CURVE_RECEIPTS.md) | All 21 curve closures, exact final declarations and direct compiler evidence |
| [Selected mathematical theorems](docs/SELECTED_THEOREMS.md) | Sixteen complete theorem headers with source-line and receipt links |
| [Research atlas](docs/RESEARCH_ATLAS.md) | The fourteen research packages, with analytic and algebraic foundations |
| [Foundational release register](docs/FOUNDATIONAL_RELEASES.md) | Canonical heights, Galois/Kummer arithmetic, CM and Rankin–Selberg |
| [Theorem and receipt index](docs/receipt-index/README.md) | Searchable historical names, axiom reports and original file locators |
| [Strong-BSD archive, 2026-12-10 to 12-12](solve/strongbsd/fullbsd-20261212) | The earlier 608-generation route, build evidence and state |
| [Research history](docs/HISTORICAL_README_2026-12-11.md) | Original comprehensive record, source provenance and detailed campaign history |

The [historical corpus index](stage1/2026-12-02/index/PASS1_SUMMARY.json), [master source reconciliation](stage2/2026-12-03/MASTER_ESTATE_SYNTHESIS.md) and [repository manifests](DATA-MANIFEST.json) preserve the larger research history: 914 campaign groups, source hashes and proof records. The original theorem counter reports **135 named weak-BSD statements** across that historical estate, including development variants.

## Credits and provenance

**Jared Wilder** directs the research and the formal BSD program, chose the routes, and owns the results. The proofs were engineered with several AI agents (GPT, Claude and Gemini models) working on shared Lean machines. Each package README names which agent's earlier modules it builds on.

- **The strong-BSD whole proof (2026-12-21)** stands on OpenAI's kernel-checked theorems in [openai/math](https://github.com/openai/math): the entire Hasse–Weil $L$-function and weak BSD over $\mathbb Q$ (`RADCOM.main`, `Rat.weakBSD`, 2026-12-19), finiteness of Sha (`Rat.finite_tateShafarevich`) and the independent points `RADCOM.independent`. TauCeti supplies Mordell–Weil (`fg_point_of_numberField`) and finite residue fields of completions. The statement and its definitions are FormalConjectures' (Google DeepMind). The characteristic-free Silverman VII.2.1 algebra began as a Gemini draft and was repaired to a kernel-checked proof inside `fullBSD_Q` over shots T30a–T36a. The chord-and-tangent reduction theory, the Tamagawa finiteness and the topology of $`E(\mathbb Q_p)`$ were built in this program over shots RS13–RS55. The continuity of translation, the classical-derivative form of the limit and the rank-by-rank split of the formula were closed in the 12-22 OM series, run with the Obligation Master's topology, limit, $`\mathbb Z_p`$ and period lanes. OpenAI's `RankCircuits.HW.Radial.nonzero` supplies the zero-free half-plane behind the positivity of the leading coefficient.
- **Claude modules:** `CountJoin.lean`, reused as `CountJoinSafe` (minimal models); `GapDConv1` (absolute convergence and Hasse bounds); `FrozenR2Fam` (eta products, cusp boundaries, modular multipliers, the genuine $g_2$ and translation formulas); and the `lawG_all` Euclidean period descent, adapted in `GaussianPeriods`.
- **GPT modules:** the native Hasse–Weil coefficients, the primitive Gauss twist, entire continuation, native Fourier and period work, and the unconditional rank-two descent.
- **CslibFrontier:** character sums and Hasse point counts, used in the CM31 Euler-factor packages.
- **Mathlib:** finite and infinite Galois theory, Frobenius, modular forms and analysis. Private $q$-series helper lemmas from the pinned `Mathlib/NumberTheory/ModularForms/QExpansion.lean` are adapted in `Ramanujan.lean`.
- **Upstream elliptic-curve work:** Michael Stoll's formal Mordell–Weil development, which the Mordell–Weil rank arguments use. David Kurniadi Angdinata's elliptic divisibility sequences (Mathlib PR 13782, Apache-2.0). Mathlib PR 41197 (universal scalar multiplication).

Classical theorems formalized here are credited to their discoverers; the formal proofs are this program's contribution. The package sources keep these attributions in their headers.

## How to cite

The repository ships a [`CITATION.cff`](CITATION.cff), so GitHub's "Cite this repository" button gives APA and BibTeX.

```bibtex
@software{Wilder_BSD_2026,
  author  = {Wilder, Jared},
  title   = {Birch and Swinnerton-Dyer in Lean 4: strong BSD over $\mathbb{Q}$ to one kernel
             error, the BSD formula, and kernel-checked weak BSD at analytic rank two},
  year    = {2026},
  month   = dec,
  url     = {https://github.com/jaredwilder/weak-bsd-analytic-rank-two},
  note    = {Whole-theorem Lean proof of FormalConjectures' StrongBSD for every elliptic curve over
             $\mathbb{Q}$ at one kernel error, the BSD leading-term formula itself, held as its
             rationality and p-parts at rank 0, 1 and at least 2; every other conjunct and every
             local fact kernel-checked;
             21 unconditional curve-specific weak-BSD theorems, six at analytic rank two
             (n = 34, 41, 137, 257, 313, 353)}
}

@misc{Wilder_StrongBSD_Q_2026,
  author       = {Wilder, Jared},
  title        = {Strong {B}irch--{S}winnerton-{D}yer over $\mathbb{Q}$ in {L}ean 4: the whole theorem
                  down to the {B}irch--{S}winnerton-{D}yer formula},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/jaredwilder/weak-bsd-analytic-rank-two/tree/main/solve/strongbsd/fullbsd-20261221}},
  note         = {Lean v4.34.1, Mathlib d13f23b7; one kernel error, the BSD formula
                  $L^{(r)}(E,1)/r! = \Omega\,\mathrm{Reg}\,|\text{Sha}|\prod c_p/|E_{\mathrm{tors}}|^2$}
}
```

When you build on a specific theorem, cite its declaration name and the kernel log listed beside it in the [theorem table](#theorem-table) or the [curve register](docs/CURVE_RECEIPTS.md).
