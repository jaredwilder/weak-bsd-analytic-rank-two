# Birch and Swinnerton-Dyer in Lean 4

**Jared Wilder · Formal arithmetic geometry · Lean 4**

![Birch and Swinnerton-Dyer research program](docs/bsd-overview.svg)

**The strong Birch and Swinnerton-Dyer conjecture for every elliptic curve over $\mathbb Q$, stated word for word as Google DeepMind's FormalConjectures states it, now compiles in Lean with two kernel errors.** One of them is the Birch and Swinnerton-Dyer leading-term formula itself, $\lim_{s\to1}L(E,s)/(s-1)^r=\Omega\,\mathrm{Reg}\,\lvert\text{Ш}\rvert\prod c_p/\lvert E_{\mathrm{tors}}\rvert^2$, which is the open heart of the Millennium Problem. The other is one textbook local fact: translation by a point is continuous on $E(\mathbb Q_p)$. Everything else in the conjecture is checked by the Lean kernel in a single 3,666-line file. That includes analytic continuation, order of vanishing equal to rank, finiteness of Sha, and the full chord-and-tangent theory of Silverman's Chapter VII in every characteristic. It also includes the finiteness of every Tamagawa number, the compactness of $E(\mathbb Q_p)$ and the positivity of the leading coefficient. Underneath sits the program that got here: **21 unconditional curve-specific weak-BSD theorems**, six of them at analytic rank two, kernel-checked from 2 December 2026, seventeen days before the first general weak-BSD proof appeared.

| **2** | **1** | **1** | **129** | **45** | **21** | **6** |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| Kernel errors in the whole-theorem proof of strong BSD over $\mathbb Q$, each at a named hole | Open statement left: the BSD leading-term formula | Local fact left: continuity of translation on $E(\mathbb Q_p)$ | Supporting theorems and lemmas that compile with zero errors in the same file | Kernel-checked pieces from the three frontier campaigns | Unconditional weak-BSD curve theorems | Curves of analytic rank two |
| [The whole theorem](#strong-bsd-over-q-the-whole-theorem) | [Named-hole map](#the-named-hole-map) | [Named-hole map](#the-named-hole-map) | [Theorem table](#theorem-table) | [Campaigns](#the-frontier-campaigns) | [Curve receipts](docs/CURVE_RECEIPTS.md) | [Rank-two proofs](#analytic-rank-two) |

**Go to:** [Strong BSD](#strong-bsd-over-q-the-whole-theorem) · [How it was won](#how-the-whole-theorem-came-down) · [Theorem table](#theorem-table) · [Named-hole map](#the-named-hole-map) · [The leading-term formula](#the-leading-term-formula-in-classical-form) · [Per-rank frame](#the-per-rank-frame) · [Campaigns](#the-frontier-campaigns) · [E34 measured](#e34-the-rank-two-wall-measured) · [5077a1 measured](#5077a1-the-rank-three-wall-measured) · [E34 p-adic](#e34-p-adic-regulators-and-point-counts) · [Obligation graph](#the-obligation-graph) · [Weak BSD by curve](#curve-specific-weak-bsd) · [How E34 closes](#how-e34-closes) · [General theorems](#general-theorems) · [Exact certificates](#exact-analytic-certificates) · [Library](#mathematical-library) · [Packages](#research-packages) · [Reproducibility](#proofs-and-reproducibility) · [Credits](#credits-and-provenance) · [How to cite](#how-to-cite)

## Strong BSD over Q: the whole theorem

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

The period, regulator, Tamagawa product and BSD quotient are FormalConjectures' own definitions (commit `3858303e`, `FormalConjectures/Millennium/BSD.lean`), after Dokchitser and Dokchitser, *Annals of Math.* 172 (2010), Conjecture 2.1. The statement was frozen before the first shot ([frozen statement](solve/strongbsd/fullbsd-20261221/Frozen_fullBSD_Q.lean), [question lock](solve/strongbsd/fullbsd-20261221/QUESTION-LOCK.json)). In every lead proof file (T41a, T46a, RS19b, RS55a and the composed RS57b), the definitions and statement block hash identically to the frozen file once comments, whitespace and the heartbeat option are normalized.

**The proof file.** [`RS55a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean) proves `FullBSDQ.fullBSD_Q` in one 3,666-line file. Its kernel [log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log) reports 2 errors. Each is an unsolved goal at a hole the proof names: `Q2a_limit_at_one` and `Q4a_translate_lift_pairs`. The file contains no `sorry`, `admit`, `native_decide` or added axiom. Above the main theorem (line 3142), 129 supporting theorems and lemmas compile in the same file with zero errors. The axiom report of the whole theorem is `[propext, sorryAx, Classical.choice, Quot.sound]` (log line 984), and `sorryAx` enters only through the two named holes.

### How the proof is built

| Conjunct | How it closes in `fullBSD_Q` |
|---|---|
| ① Analytic continuation | `L` is OpenAI's entire Hasse–Weil $L$-function, from `OAI.NumberTheory.BSD.RADCOM.main` ([RS55a:3272](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3272)). |
| ② Order equals rank | The same call returns OpenAI's weak BSD over $\mathbb Q$ (`Rat.weakBSD`, Lean, 2026-12-19). |
| ③ Sha is finite | `WeierstrassCurve.Affine.Rat.finite_tateShafarevich` ([RS55a:3290](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3290)). Mordell–Weil comes from TauCeti's `fg_point_of_numberField`. |
| ④ Leading coefficient | Write $c$ for the trailing coefficient of $L$ at $1$ and $R=\lvert\text{Ш}\rvert\prod c_p/\lvert E_{\mathrm{tors}}\rvert^2$. The proof reads $c=R\cdot\Omega\cdot\mathrm{Reg}$ off the leading-term limit ([RS55a:3310](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3310)) through `tendsto_nhds_unique`. Then it checks that $R$ is a positive rational and that $c$ is the BSD quotient ([RS55a:3649](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3649)). The Tamagawa product is nonzero because every local component group is finite, and that finiteness is proved in the file at every prime. |

Inside ④ the kernel has already accepted the following:

- **The leading coefficient is a positive real number, for every curve** ([RS55a:3315](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3315)). $L$ has no zero with $\mathrm{Re}\,s>1$, by OpenAI's `RankCircuits.HW.Radial.nonzero`. It is real on $(1,\infty)$, by the reflection $M(s)=\overline{L(\bar s)}$ and the identity theorem. It tends to $1$ as $\sigma\to\infty$, so it is positive on the whole half-line by the intermediate value theorem ([RS55a:3402](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3402)). The trailing coefficient is the limit of $L(\sigma)/(\sigma-1)^r$, so it is real, nonnegative and nonzero.
- **Positivity of the factors.** $\Omega>0$ (`realPeriod_pos`, [RS55a:1078](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1078)) and $\mathrm{Reg}\neq0$ (`regulator_ne_zero`, [RS55a:705](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L705)) come from Jared Wilder's Tower, which compiles inside this file on the openai/math stack (Lean v4.34.1).
- **The Gram index at every rank.** `FullBSDTower.gram_index_sq_any_rank` ([RS55a:856](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L856)) proves $\det\mathrm{Gram}(P_1,\dots,P_r)=n^2\,\mathrm{Reg}(E)$ with $n>0$ for rank-many points independent modulo torsion. Its axiom report is standard ([RS12d log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS12d_fullBSD_Q.log), line 871).
- **The group law on $E(\mathbb Q_p)$ and its reduction, Silverman Chapter VII in full.**
  - Proposition VII.2.1 holds in every characteristic, including 2 and 3 (`nonsingular_of_line_on_cubic`, [RS55a:1665](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1665)).
  - The chord case: the sum of two nonsingular inequivalent points is a nonzero vector (`addXYZ_ne_zero_of_map`, [RS55a:1966](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1966)). The chord through two distinct points is nonzero (`cross3_ne_zero_of_map`, [RS55a:2120](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2120)), and its third point lies on the chord by a polynomial identity (`dot3_cross3_negVec_addXYZ`, [RS55a:2021](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2021)).
  - The tangent case: the reduced chord is the tangent line, by a Taylor expansion of the cubic (`taylor_tangent_dvd`, `tangent_of_direction`, `reduced_chord_is_tangent`, [RS55a:2177–2243](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2177)). The third point is then nonsingular (`nonsingular_third_of_tangent`, [RS55a:2191](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2191)).
  - Over a discrete valuation ring every nonzero vector is $\pi^n$ times a primitive one (`exists_primitive_factor`). Nonsingular reduction forces a primitive representative (`exists_isUnit_of_nonsingular_residue`). In the tangent case the class of the sum is the primitive part of the chord point (`add_eq_smul_of_not_equiv`).
  - So $E_0(\mathbb Q_p)$, the points with nonsingular reduction, is a subgroup.
- **Tamagawa numbers are finite at every prime.**
  - At good primes, $E_0=E(\mathbb Q_p)$ and the Tamagawa factor is 1 (`smooth_of_good`, `E0_all_of_good`, `finite_E0_quotient`, [RS55a:2357–2443](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2357)).
  - At bad primes, $E(\mathbb Q_p)$ carries the quotient topology from primitive $\mathbb Z_p$-solutions. In that topology it is compact and Hausdorff (`compactSpace_intTop`, `t2Space_intTop`, `isClosedMap_toPtR`, [RS55a:2861–2908](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2861)), and $E_0$ is open in it (`preimage_E0_open`, [RS55a:2964](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2964)). An open subgroup of a compact group has finite index (`finite_E0_quotient_bad`, [RS55a:2944](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2944)).
  - At the call site ([RS55a:3613](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3613)) the kernel takes $\mathbb Z_p$ compact through `padicIntEquiv`. It takes the residue field to be $\mathbb Z/p$, and the integral model's base change to be elliptic.
  - The single input still named is continuity of translation by a point, `Q4a_translate_lift_pairs`.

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
| [RS47d](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS47d_fullBSD_Q.lean) | 2 | $\mathbb Z_p$ is compact and the residue field of $\mathcal O_v$ is $\mathbb Z/p$, inside the proof |
| [RS50a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS50a_fullBSD_Q.lean) | 2 | The integral model's base change is elliptic |
| [RS53a](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS53a_fullBSD_Q.lean) | 2 | $E_0$ is open in $E(\mathbb Q_p)$ |
| [RS54c](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS54c_fullBSD_Q.lean) | 2 | Separate continuity of addition reduces to translation; the formula is stated as the BSD limit |
| [**RS55a**](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean) | **2** | Translation reduces to pairs of primitive lifts, because the lift is surjective (2 named holes) |

The narrated record of every shot, RS1 to RS57, is [`SHOTLOG.md`](solve/strongbsd/fullbsd-20261221/SHOTLOG.md). [`all-shots-20261222.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261222.tar.gz) holds every whole-theorem file from RS21 on with its kernel log, and every lane file.

### Theorem table

| Statement | Status | File | Kernel receipt |
|---|---|---|---|
| `FullBSDQ.fullBSD_Q`: strong BSD for every $E/\mathbb Q$ | **Compiles; 2 kernel errors, at the 2 named holes: the BSD leading-term formula and continuity of translation on $E(\mathbb Q_p)$** | [RS55a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log), line 984 |
| The BSD limit is the classical derivative formula: for entire $L$ of order $r$ at $1$, $\lim (s-1)^{-r}L(s)=c \iff L^{(r)}(1)/r!=c$ (`bsd_limit_iff_derivative`, `trailing_eq_iteratedDeriv`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_taylor2.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.log), `EXIT 0` |
| Integer Dirichlet coefficients make every Taylor coefficient at $1$ real (`conj_symm_of_LSeries`, `iteratedDeriv_real_of_LSeries`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_real2.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.log), `EXIT 0` |
| The trailing coefficient at $1$ is a positive real for every conjugation-symmetric entire $L$ positive on $(1,\infty)$ (`trailing_pos`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [limit_pos.lean](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.log), `EXIT 0` |
| $\mathbb Z_p$ is open in $\mathbb Q_p$ and its inclusion is inducing (`ZpLane.zp_open`, `ZpLane.zp_inducing`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [zp_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.log) |
| Translation by $Q$ is continuous on $E(K_v)$ whenever some $R\neq Q$ has $Q+R\neq Q-R$ (`continuous_add_right_of_aux`). The integral and projective topologies agree, $E(K_v)$ is compact Hausdorff and $E_0$ is open (`intTop_eq_projTop`, `compactSpace_intTop`, `t2Space_intTop`, `isOpen_E0_intTop`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`**, 1,464-line lane | [topo_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.lean) | [log](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.log), `EXIT 0` |
| The leading coefficient of $L(E,s)$ at $s=1$ is a positive real number, for every $E/\mathbb Q$ | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [RS55a:3315](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L3315) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log) |
| Tamagawa finiteness: good primes in full; bad primes from compactness, Hausdorffness and openness of $E_0$ in $E(\mathbb Q_p)$ | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [RS55a:2357–2964](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L2357) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log) |
| $E_0(\mathbb Q_p)$ is a subgroup: chord and tangent cases of the reduced group law | **Kernel-accepted inside `fullBSD_Q`, zero errors** | [RS55a:1904–2243](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1904) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log) |
| **Silverman VII.2.1, characteristic-free**: a line on a Weierstrass cubic through a singular point cannot meet it in two nonsingular points or be tangent at one (`Q4aProof.nonsingular_of_line_on_cubic`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [RS55a:1665](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1665) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log), line 409 |
| Tangent case over $K_v$: the sum's class is the primitive part of the chord point (`Q4aProof.add_eq_smul_of_not_equiv`); nonsingular reduction forces a primitive representative (`exists_isUnit_of_nonsingular_residue`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [RS55a:1904–1918](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L1904) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log), lines 978 and 981 |
| **Gram index at every rank**: $\det\mathrm{Gram}(P_1,\dots,P_r)=n^2\,\mathrm{Reg}(E)$, $n>0$ (`FullBSDTower.gram_index_sq_any_rank`) | **Kernel-checked: `[propext, Classical.choice, Quot.sound]`** | [RS55a:856](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L856) | [RS12d log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS12d_fullBSD_Q.log), line 871 |
| The same theorem in the per-rank frame | **Compiles; 11 kernel errors, every one a named hole (8 classical, 3 frontier)** | [T46a_fullBSD_Q.lean](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) | [T46a log](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.log), line 1377 |
| Rank-two twist decoupling: $L=(s-1)^2g\Rightarrow L''(1)=2g(1)$ (`deriv2_mul_of_double_zero`), and rank-two BSD from a twisted height identity (`M8b2_of_twisted_identity`) | **Kernel-accepted standalone, `EXIT 0`** | [R2_twist_decoupling.lean](solve/strongbsd/fullbsd-20261221/lemmas/R2_twist_decoupling.lean) | [R2 log](solve/strongbsd/fullbsd-20261221/lemmas/R2_twist_decoupling.log) |
| $\mathrm{Reg}(E)\neq0$, $\Omega_E>0$, real-period integrability, $\lvert a_n\rvert\le n^2$, multiplicativity of $a_n$ (Jared Wilder's Tower, ported) | **Kernel-accepted inside RS55a on Lean v4.34.1** | [RS55a:134–1240](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.lean#L134) | [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log) |

### The named-hole map

These are the two named holes of `RS55a` ([distance output](solve/strongbsd/fullbsd-20261221/graph/full_proof_distance_latest.json)).

| Hole | Kind | What it states | Where its proof lives |
|---|---|---|---|
| `Q2a_limit_at_one` | **Open statement: the BSD formula** | $\lim_{s\to1,\,s\neq1}(s-1)^{-r}L(E,s)=\dfrac{\lvert\text{Ш}\rvert\prod c_p}{\lvert E_{\mathrm{tors}}\rvert^2}\cdot\Omega\cdot\mathrm{Reg}$ | The kernel-checked [limit lemmas](#the-leading-term-formula-in-classical-form) turn it into the classical statement $L^{(r)}(E,1)/r!=R\cdot\Omega\cdot\mathrm{Reg}$, an identity between two positive reals. At analytic rank $0$ and $1$ it is known for wide families of curves, through Gross–Zagier, Kolyvagin, Kato, Skinner–Urban and Jetchev–Skinner–Wan. In general it is the Millennium Problem's own formula, and the [three frontier campaigns](#the-frontier-campaigns) attack its rationality and its $p$-parts. |
| `Q4a_translate_lift_pairs` | Local | For a fixed primitive lift $p_0$, the map $p\mapsto[p_0]+[p]$ from primitive $\mathbb Z_p$-solutions to $E(\mathbb Q_p)$ is continuous | The addition formulas of $E$ are polynomial on affine patches (Silverman, *AEC* VII.6). The [topology lane](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/topo_lane.lean) proves, with standard axioms, that translation by $Q$ is continuous on $E(K_v)$ as soon as some $R\neq Q$ has $Q+R\neq Q-R$. The composed shots RS56b–RS57b supply that point with [`point_escape`](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/point_escape.lean) and wire the lane into the whole proof. |

### The leading-term formula in classical form

The frozen statement asks for the trailing coefficient of $L$ at $1$, which is a limit. Four short files, each kernel-checked on plain Mathlib `d13f23b7` with standard axioms, show that this is exactly the classical formula and that both of its sides are positive reals:

- [`limit_taylor2.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_taylor2.lean): for entire $L$ with a zero of order $r$ at $1$, the trailing coefficient is $L^{(r)}(1)/r!$ (`trailing_eq_iteratedDeriv`). The BSD limit equals $c$ exactly when $L^{(r)}(1)/r!=c$ (`bsd_limit_iff_derivative`).
- [`limit_real2.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real2.lean): an entire function that agrees with a Dirichlet series with integer coefficients on $\mathrm{Re}\,s>3/2$ is conjugation-symmetric (`conj_symm_of_LSeries`). Every derivative at $1$ is then real (`iteratedDeriv_real_of_LSeries`).
- [`limit_pos.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_pos.lean): if such an $L$ is positive on $(1,\infty)$, its trailing coefficient at $1$ has imaginary part $0$ and positive real part (`trailing_pos`).
- [`limit_real.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_real.lean): the reflection lemma for derivatives of a conjugation-symmetric function.
- [`limit_lane.lean`](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_lane.lean): the analytic lemmas exactly as they sit inside RS57b, copied verbatim and fired alone ([log](solve/strongbsd/fullbsd-20261221/lemmas/leading-term-limit/limit_lane.log), `EXIT 0`, standard axioms on all five).

**One statement from the end.** The composed whole proof [`RS57b_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/composed/RS57b_fullBSD_Q.lean) carries the limit lemmas, the topology lane, `point_escape` and the $\mathbb Z_p$ lemmas into `fullBSD_Q`. Its only unguarded named hole is the BSD formula in its classical real form, `Q2a_real_derivative_form`: $\mathrm{Re}\,L^{(r)}(E,1)/r!=\dfrac{\lvert\text{Ш}\rvert\prod c_p}{\lvert E_{\mathrm{tors}}\rvert^2}\cdot\Omega\cdot\mathrm{Reg}$ in $\mathbb R$. Its two guarded topology goals, $\mathbb Z_p$ open in $\mathbb Q_p$ and the inclusion inducing, are kernel-checked on their own route ([zp_lane.lean](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.lean), [log](solve/strongbsd/fullbsd-20261221/lemmas/local-topology/zp_lane.log): `zp_open` and `zp_inducing`, standard axioms). RS57b fires on the campaign box the moment its import build completes. Its build recipe is beside it.

### The per-rank frame

[`T46a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) proves the same frozen theorem with the leading formula taken rank by rank. Its [log](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.log) reports 11 errors at 11 named holes. It shows exactly what the formula's rationality costs at each rank:

- **Rank zero.** The regulator is exactly 1, through the empty determinant ([T46a:2021](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2021)). $L(E,1)$ is real ([T46a:2073](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2073)). What is left is `M8a_twisted_leading_identity`, the classical statement $L(E,1)/\Omega\in\mathbb Q$.
- **Every positive rank.** The leading coefficient equals the cofactor value $g(1)$, where $L=(s-1)^r g$ near $1$ ([T46a:2129](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2129)). It is then spoken on OpenAI's explicit independent points `RADCOM.independent` ([T46a:2138](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2138)). For an auxiliary twist $L_D$ with $L_D(1)\neq0$, the trailing coefficient of $L\cdot L_D$ is the trailing coefficient of $L$ times $L_D(1)$ ([T46a:2180](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2180)).
- **Rank one.** The Gram index closes through `pairing_eq_index_sq_mul_reg` ([T46a:2162](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean#L2162)). What is left is `GZ_on_OAI_points_r1`, the classical Gross–Zagier formula.
- **Rank two, and rank three and up.** The Gram index closes at every rank. What is left is one twisted height identity per rank, `GZ_on_OAI_points_r2` and `GZ_on_OAI_points_r3`: $L^{(r)}(E_K,1)/r! = c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)$ with $c\in\mathbb Q$, for $K=\mathbb Q(\sqrt D)$.

The earlier milestones of this frame are vaulted beside it. [`T41a`](solve/strongbsd/fullbsd-20261221/whole-proof/T41a_fullBSD_Q.lean) reached 11 errors with the Gram index open at ranks two and three. [`T43a`](solve/strongbsd/fullbsd-20261221/whole-proof/T43a_fullBSD_Q.lean) merged those into one any-rank lemma, and T44a–T46a proved it.

### The frontier campaigns

Each frontier statement carries a forged Wilder Problem: the capability that is missing, the obstruction, the exact problem, its sub-problems and falsifiers. All three campaigns run on one rented Lean box built on the same import stack as the frozen theorem ([stack lock](solve/strongbsd/fullbsd-20261221/graph/QUESTION-LOCK-campaign-box-stack.json)). Together they have 45 kernel-checked pieces. Their full records, kernel jobs, sealed lemmas and cable receipts are in [`wilder/campaigns`](solve/strongbsd/fullbsd-20261221/wilder/campaigns).

| Wilder Problem | The statement it attacks | First target | Record |
|---|---|---|---|
| [Rank-two twisted height identity](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-rank2-twisted-height-identity.md) | $L''(E_K,1)=c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)$, $c\in\mathbb Q$, a number-field higher Gross–Zagier formula | Jared Wilder's CM curve $E_{34}$, as a Hecke $L$-function of $\mathbb Q(i)$ | Round 14 of 20. **15 kernel-checked pieces.** They are the rank-two twisted derivative rule and the twisted identity derived from a rational leading ratio, in two forms. They also cover arithmetic data for $E_{34}$ and $E_{41}$: generators on the curve, 2-torsion, both descents of $E_{34}$, conductors, the fundamental twist discriminant, the period ratio and the BSD ratio. |
| [Rank ≥ 3 twisted height identity](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-rank-ge3-twisted-height-identity.md) | $L'''(E_K,1)/3!=c\cdot\Omega\cdot\mathrm{Reg}\cdot L(E^D,1)$ | 5077a1, the smallest rank-three curve over $\mathbb Q$ | Round 11 of 20. **5 kernel-checked pieces**: rank-three twist decoupling, order three of $L\cdot L_D$, the three 5077a1 generators on the curve, and the native names of the $L$-function and its trailing coefficient. [Measured](#5077a1-the-rank-three-wall-measured): $c=1$ at full precision. |
| [Exact $p$-part of the leading term](solve/strongbsd/fullbsd-20261221/wilder/WP-bsd-padic-archimedean-leading-term.md) | $v_p(q)=v_p\lvert\text{Ш}\rvert+v_p\prod c_\ell-2v_p\lvert E_{\mathrm{tors}}\rvert$ | $E_{34}$, where Rubin's CM main conjecture holds at every $p\ge3$ | All 50 rounds run; closed by Jared Wilder at 50 of 50. **25 kernel-checked pieces**, listed [below](#e34-p-adic-regulators-and-point-counts). [Ore packet](solve/strongbsd/fullbsd-20261221/wilder/campaigns/padic-archimedean-leading-term/ORE-PACKET.md): 10 gold rows, 0 kills. |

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

So $L'''(E,1)/3! = \Omega\cdot\mathrm{Reg}$ at full working precision, which is the strong-BSD prediction with $\lvert\text{Ш}\rvert=1$. Over $K=\mathbb Q(\sqrt D)$ for $D=-3,-4,-7$, the twisted quotient $L'''(E_K,1)/3!\,/\,(\Omega\cdot\mathrm{Reg}\cdot L(E^D,1))$ is the same rational $c=1$ at every one of those $D$. That is the twist decoupling of the per-rank frame, measured on the curve the rank-three identity has to be proved for.

### E34 p-adic regulators and point counts

The $p$-part campaign measured the $p$-adic regulator of $E_{34}$ at every good ordinary prime $5\le p<100$ with PARI/GP 2.13.3 ([output](solve/strongbsd/fullbsd-20261221/wilder/campaigns/padic-archimedean-leading-term/p1.out)). These are the primes $p\equiv1\pmod 4$, because $E_{34}$ has CM by $\mathbb Z[i]$, other than the bad prime $17$:

| $p$ | 5 | 13 | 29 | 37 | 41 | 53 | 61 | 73 | 89 | 97 |
|---|---|---|---|---|---|---|---|---|---|---|
| $v_p(\mathrm{Reg}_p(E_{34}))$ | 2 | 2 | 2 | 2 | 2 | 2 | 3 | 2 | 2 | 2 |

The $p$-adic regulator is nonzero at all ten primes. The leading $p$-adic digits of each measured value are kernel-checked ([digit certificate](solve/strongbsd/fullbsd-20261221/wilder/campaigns/e34-regp-digit-cert.cable.json)). Nonvanishing of $\mathrm{Reg}_p$ is the input that Schneider and Perrin-Riou's $p$-adic BSD needs at rank two, and it is open in general. On $E_{34}$ it now stands measured at every prime the Wilder Problem names.

The campaign's 25 kernel-checked pieces lay the arithmetic of $E_{34}$ under that measurement, each with its cable receipt in [`wilder/campaigns`](solve/strongbsd/fullbsd-20261221/wilder/campaigns):

- **Ordinary at every prime $p\equiv1\pmod4$, for all such primes at once.** For every prime $p\equiv1\pmod4$ other than $17$, $a_p(E_{34})\neq0$ (`e34-ord-general`) and $a_p\equiv2\pmod4$ (`e34-ap-2mod4`). For every prime $p\equiv3\pmod4$, every curve $y^2=x^3-Ax$ has exactly $p$ affine points mod $p$, so $E_{34}$ is supersingular there with $a_p=0$ (`e34-cm-supersingular-count`, `e34-ap-zero-ss`). For every odd prime $p\neq17$, $4\mid\#E_{34}(\mathbb F_p)$ (`e34-four-divides-Np-all`).
- **Point counts at every ordinary prime below 100.** The counts at $p=5,13$ and $37,41$ are checked in pairs, and $53,61,73$ singly. At $89$ and $97$ they are checked as character sums. For example, $E_{34}$ has 67 affine points mod 53, 71 mod 61 and 67 mod 73, so $a_{53}=-14$, $a_{61}=-10$ and $a_{73}=6$ ([check script](solve/strongbsd/fullbsd-20261221/tools/ap_ordinary.py)). $E_{34}$ is non-anomalous at all ten primes (`e34-nonanomalous-ord`).
- **The global data.** The discriminant is $2^{12}\cdot17^6$ (`e34-disc`), and the 2-torsion is checked (`e34-two-torsion`). The generators are nonsingular. The doublings $2P_1$ and $2P_2$ and the sum $P_1+P_2$ are computed exactly on the curve.
- **The shape of the $p$-part.** Rubin and Perrin-Riou's $p$-adic leading-term formula, together with the $p$-adic/archimedean comparison, gives exactly the valuation identity of the open statement at $p$ (`e34-P2-comparison-shape`).

### The obligation graph

![Obligation graph of fullBSD_Q](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.png)

The graph draws every obligation under `fullBSD_Q`, coloured by who closed it, and each closed box names its Lean declaration and its kernel receipt. The vaulted build has 53 nodes and 55 edges, and 28 of the obligations are closed by a kernel receipt. Its rule is that a box is closed only by a declaration with no `sorry` and a standard-axiom receipt. [Interactive graph](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.html) · [SVG](solve/strongbsd/fullbsd-20261221/graph/obligation-graph.svg) · [obligations.json](solve/strongbsd/fullbsd-20261221/graph/obligations.json) · [builder](solve/strongbsd/fullbsd-20261221/graph/build_graph.py) · [graph notes](solve/strongbsd/fullbsd-20261221/graph/README.md)

**The whole record.** [`SHOTLOG.md`](solve/strongbsd/fullbsd-20261221/SHOTLOG.md) narrates every shot, from the 12-11 freeze through the restart series RS1–RS57. The restart's milestone shots and their logs are in [`whole-proof/restart`](solve/strongbsd/fullbsd-20261221/whole-proof/restart). The composed shots waiting on the campaign box are in [`whole-proof/composed`](solve/strongbsd/fullbsd-20261221/whole-proof/composed). [`all-shots-20261221.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261221.tar.gz) holds all 287 whole-theorem files of 2026-12-21 up to RS20, every kernel log, the shot archive, the Obligation Master's inbox and the graph tooling. [`all-shots-20261222.tar.gz`](solve/strongbsd/fullbsd-20261221/all-shots-20261222.tar.gz) holds RS21 onward. The [fire tools](solve/strongbsd/fullbsd-20261221/tools) are `shot.py`, `fire.sh`, `fire_gate.py`, `fire_campaign.sh`, the lane firers and the campaign stack builder.

**The earlier route (2026-12-10 to 12-12).** Before OpenAI's general weak-BSD proof, this program attacked conjuncts ② and ③ directly. That route produced 608 whole-theorem generations, and the best of them, `TB15_285R1_fullBSD_Q.lean`, is 2,386 lines with no `sorry` and five kernel errors. It is archived in full: [source](solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.lean) · [608-generation archive](solve/strongbsd/fullbsd-20261212) · [state record](solve/strongbsd/fullbsd-20261212/STATE.md) · [Tower](solve/strongbsd/tower/Tower.lean) · [cohomology and Kummer modules](solve/strongbsd/sha).

## Curve-specific weak BSD

For an elliptic curve $E$ over $\mathbb Q$, the formal weak-BSD result establishes meromorphic continuation of the Hasse–Weil $L$-function and

$$
\boxed{\mathrm{ord}_{s=1}\,L(E,s)=\mathrm{rank}\,E(\mathbb Q).}
$$

The repository records **21 unconditional curve-specific closures** across analytic ranks zero, one and two. The rank-two closures for $E_{41}$ and $E_{137}$ are dated 2026-12-02 in the [disclosure](DISCLOSURE-2026-12-02.md), seventeen days before OpenAI released its general weak-BSD proof over $\mathbb Q$ (Lean, 2026-12-19). These proofs are separate and explicit: each one computes its own central zero and its own second-derivative certificate. Every curve has a source-and-receipt entry in the [complete proof register](docs/CURVE_RECEIPTS.md).

| Status | Curves and statements | What is proved |
|---|---|---|
| **Closed: unconditional weak BSD (21 curves)** | Rank two: $E_n$ for $n = 34, 41, 137, 257, 313, 353$. Rank one: $n = 5, 13, 29, 37, 53, 61$. Rank zero: four curves in 32a, four curves in 36a, and $E_3$. | FormalConjectures' own `WeakBSD` statement for each curve, with standard axioms only. |
| **Exact algebraic rank** | Rank two: $n = 457, 761$. Rank zero: $n = 11, 19, 43, 59, 67$. | Exact Mordell–Weil rank in Lean, and Farey central-value certificates for 457 and 761. The `E457Final` and `E761Final` assemblies stopped on import errors, which the [Dec 4 inventory](evidence/bsd-native-cusp-strike-20261204/CLAUDE_DEC4_DELTA.json) records. |
| **Reduction gate: $E_{2605}$** | $E_{2605}: y^2 = x^3 - 2605^2x$ and its base change to $K = \mathbb Q(\sqrt{-31})$ | Unconditional $\mathrm{rank}\,E_{2605}(K) \ge 3$. Global $L$-function factorization $L(E/K,s) = L(E,s)\,L(E^{(-31)},s)$ at every prime. A bundled weight-two cusp form of level $217152800$. Real cusp descent. The $\Delta=-31$ CM class field. Unramified Kummer detection. Algebraic descent of the level-32 map at the CM inputs. The proved equivalence $\mathrm{deriv}\,L\,1 = 0 \iff \mathrm{WeakBSD}(E_{2605})$. The next step is the vanishing $\mathrm{deriv}\,L\,1 = 0$, through Gross–Zagier and Kolyvagin. |

The final declaration of every curve theorem, and every package endpoint, has a transitive axiom report that lists only `propext`, `Classical.choice` and `Quot.sound`. None of them depends on `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`, so no `native_decide` appears anywhere in their dependency cones. Development receipts also print superseded variants; for example, the E5 output lists `E5_weakBSD_B2` beside the clean final `E5_weakBSD`. Those variants are kept as history and are not counted.

### Analytic rank two

For the congruent-number family $E_n:y^2=x^3-n^2x$, six final Lean theorems prove that the analytic rank and the algebraic rank are both exactly two. Each one proves central vanishing from an exact character-twisted boundary sum of modular periods. It proves $L'(E_n,1)=0$ from the functional equation, and $L''(E_n,1)\neq0$ from a kernel-checked lower bound on a log-squared Mellin moment. It joins these to a Lean Mordell–Weil proof that the rank is exactly two.

| $n$ | Final theorem | Central zero | Second-derivative certificate | Lean proof | Original compiler receipt |
|---:|---|---|---|---|---|
| **34** | `E34Cert.actual_E34_weakBSD` | 136-term $\chi_{136}$ boundary sum | 300 coefficients, 22 nodes, 21 signed panels, lower bound $6821/100$ | [E34FullClose.lean](evidence/bsd-e34-full-close-20261203/E34FullClose.lean) | [Final replay](evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) |
| **41** | `E41_weakBSD_final` | 41-term $\chi_{41}$ boundary sum | 300-coefficient head, lower bound $100$ | [E41Final6.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Axiom report](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) |
| **137** | `E137_weakBSD_final` | 137-term $\chi_{137}$ boundary sum | 1,099-coefficient head, lower bound $400$ | [E137Final_c.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Compilation](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) |
| **257** | `E257_weakBSD_final` | 257-term $\chi_{257}$ boundary sum | 2,099-coefficient head, lower bound $900$ | [E257Final.lean](solve/gapiso/rank2final/E257Final.lean) | [Compilation](solve/gapiso/rank2final/E257Final.log) |
| **313** | `E313_weakBSD_final` | 313-term $\chi_{313}$ boundary sum | 2,599-coefficient head, lower bound $1000$ | [E313Final.lean](solve/gapiso/rank2final/E313Final.lean) | [Compilation](solve/gapiso/rank2final/E313Final.log) |
| **353** | `E353_weakBSD_final` | 353-term $\chi_{353}$ boundary sum | 3,499-coefficient head, lower bound $500$ | [E353Final.lean](solve/gapiso/rank2final/E353Final.lean) | [Compilation](solve/gapiso/rank2final/E353Final.log) |

For $n = 41, 137, 257, 313, 353$, the certificate is `logsq_pos_of_cert` in each curve's bridge module (for example [E257Bridge.lean](oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/bridgefam/E257Bridge.lean)). It bounds the first $K$ terms of $\int_1^\infty(\log t)^2F(t)\,dt$ from below by the stated constant. It then bounds the remaining tail by $\frac{4}{c^3(K+1)}\,e^{-c(K+1)}\,(1-e^{-c})^{-1}$, using $|a_k|\le(k+1)^2$ with $c = 2\pi/\sqrt{32n^2}$. The kernel checks that the tail is smaller than the head bound. The central sums run over the twisted Farey boundary of $f_{32}=\eta(4z)^2\eta(8z)^2$ on $\Gamma_0(32)$.

### How E34 closes

The proof for $E_{34}: y^2 = x^3 - 1156x$ is the most self-contained rank-two closure in the repository. It is split across the [central-strike package](evidence/bsd-e34-central-strike-20261203) (5 modules, 17 audited endpoints) and the [full-close package](evidence/bsd-e34-full-close-20261203) (80 modules, 115 audited endpoints). The same curve is now the first target of the rank-two strong-BSD identity, and its leading term is [measured above](#e34-the-rank-two-wall-measured).

- **No Tunnell or Waldspurger theorem is assumed.** The central value $L(E_{34},1)=0$ is proved exactly. `E34FareyLink.quadraticCharacter136_boundary_sum_vanishes` shows that the 136-term sum $\sum_{a=0}^{135}\chi_{136}(a)\,(B(a/136)-B_\infty)$ vanishes for every period function $B$ satisfying the period law. The input is the certified conductor-136 complex Farey data. `E34Central.actual_E34_central_zero` turns this into `actualE34AnalyticL 1 = 0`.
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
| **Arbitrary-rank descent** | `weakBSD_rank_of_descent` turns analytic order, rational 2-torsion and an exact descent quotient bound into weak BSD for arbitrary rank. |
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
  with the exceptional values $h=-16$ and $h=8$ discharged (`BSDArith.B_twelve`).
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

- **Jacobi sums of lifted characters, without Davenport–Hasse.** `BSDLift.jacobi_lift` proves $J_{\mathrm{lift}} = -J^2$ for norm-lifted characters over a quadratic extension. The proof uses complementary square fibres, two explicit coordinate bijections and finite sums.
- **Point counts over quadratic extensions.** `BSDLift.quadratic_point_count` proves
  $$
  \#E(\mathbb F_{q^2}) = (q+1)^2 - (q+1-\#E(\mathbb F_q))^2
  $$
  for $y^2=x^3-n^2x$, every odd finite field and every $n\neq0$, in both the ordinary and supersingular cases.
- **Residue fields at every finite place of every number field.** `BSDLift.residueEquiv` gives the canonical ring equivalence $(\mathcal O_K/v) \simeq \mathrm{ResidueField}(\mathcal O_{K,v})$ between the quotient and the completion's residue field.
- **Good-reduction Euler polynomials at residue characteristic 3.** The short-Weierstrass change-of-model, counting and polynomial lemmas (`BSDExcept.integral_change_short`, `card_point_minimal_short`, `short_good_poly`, `degreeOne_short`) remove the usual $p\ge5$ restriction.
- **No multiplicative reduction for these CM curves.** `BSDExcept.no_mult_cm` rules out multiplicative reduction for $y^2=x^3-n^2x$ directly from $c_4^3 = 1728\,\Delta$.
- **A global product with zero exceptions.** `BSDExcept.native_global_LFunction` proves `EK.LFunction = E.LFunction * Et.LFunction`, a Dirichlet convolution of the actual Mathlib arithmetic functions, at **every** prime, including the bad and ramified set $\{2,3,5,31,521\}$. `BSDExcept.native_global_LSeries` gives the product of $L$-series on $\mathrm{Re}(s)>3/2$.
- **Both continuations discharged.** `BSDExcept.true_native_product_gate` discharges both analytic continuations and the nonzero central value $L(E_{80755},1)\neq0$ of the twist.
- **The rank gate.** `BSDExcept.true_native_rank3_gate` proves, unconditionally, $3 \le$ `Module.finrank ℤ EK.toAffine.Point`. It also builds an actual continuation $L$ of $L(E_{2605}/K,s)$ with $L(1)=0$, and proves $\mathrm{deriv}\,L\,1=0 \iff \mathrm{WeakBSD}(E_{2605})$.

### Complex multiplication and the $\Delta=-31$ class field

[`bsd-cm31-algebraic-models`](evidence/bsd-cm31-algebraic-models-20261204) (8 modules, 26 endpoints) · [`bsd-cm31-integral-j`](evidence/bsd-cm31-integral-j-20261205) (3 modules, 10 endpoints) · [`bsd-cm31-exact-class-field`](evidence/bsd-cm31-exact-class-field-20261205) (9 modules, 29 endpoints).

- **Nonzero discriminant for an arbitrary period lattice.** The Weierstrass ℘ function is surjective, by Liouville (`BSDCM.wp_surj`). The cubic has no double root, by uniqueness for the elliptic ODE (`BSDCM.no_double_root`). Hence the discriminant is nonzero (`BSDCM.disc_ne`).
- **The classical degree-2 modular polynomial**, $\Phi_2(j(L), j(2L)) = 0$, is proved from scratch on true complex Weierstrass invariants (`BSDCM.Phi_two`), with no modular-polynomial premise.
- **Algebraicity from an odd cycle.** Any triangle of complex $j$-values satisfying $\Phi_2$ is algebraic. A transcendental value would embed $\mathbb Q[X]$; specializing the integral closure at $X=0$ forces both neighbours to $54000$, contradicting $\Phi_2(54000,54000)\neq0$ (`BSDCM.triangle_algebraic`).
- **Integrality.** A multiplication-matrix cubic norm identity (`CubicNorm`) and a degree-40 elimination polynomial whose factorization is verified by Lean `ring` (`CMAnnihilator`) give a monic degree-13 polynomial $P_{\mathrm{cm}}\in\mathbb Z[X]$ that annihilates the three actual CM $j$-values. Hence each value is `IsIntegral ℤ` (`BSDCM.actual_CM_integral`, `Pcm_degree`).
- **The exact class polynomial and field.** The three literal conductor-level CM lattice invariants have the irreducible minimal polynomial
  $$
  X^3 + 39491307\,X^2 - 58682638134\,X + 1566028350940383,
  $$
  the classical Hilbert class polynomial of discriminant $-31$ (`BSDClass.actual_minpoly`). The chain runs as follows. An Eisenstein $q$-series comes from genuine lattice sums, with a rational geometric tail bound (`PrincipalQ`, `PrincipalBound`). The principal root is isolated below $-4000000$ (`PrincipalRoot`). Membership is propagated while the large third neighbour is excluded (`Neighbor`). An explicit change of basis reaches all three literal conductor-level lattices (`ActualClass`). Irreducibility is proved mod 2 (`CubicField`). The Vandermonde square is $-31\cdot3503434660075044981^2$ (`ExactField.V_square`). The generated field is $\mathbb Q(j_0,\sqrt{-31})$, of degree exactly six (`DegreeSix`, `BSDClass.exact_source_field`). The next step is the class-field reciprocity action on the $E_{2605}$ target CM images.

### The $E_{2605}$ modular parametrization and real cusp descent

[`bsd-e2605-modular-param`](evidence/bsd-e2605-modular-param-20261204) (10 modules, 26 endpoints) · [`bsd-e2605-real-cusp-descent`](evidence/bsd-e2605-real-cusp-descent-20261204) (9 modules, 30 endpoints).

- **An actual bundled cusp form.** `BSDTwist.cusp2605` is a `CuspForm (Gamma0 217152800) 2`, where $217152800 = 32\cdot2605^2$. Its coefficients equal the native Hasse–Weil coefficients of $E_{2605}$ for every $n$ (`cusp_coeff`), and its Mathlib $L$-function is an analytic continuation (`cusp_continuation`). The level is an upper level; minimality and newness are separate statements.
- **An affine period law** on $\Gamma_0(2)$, transported to $\Gamma_0(32)$ and then to $\Gamma_0(217152800)$. It is proved by Euclidean descent, with exact multiplier $i^k$ and translation in $\mathbb Z[i]P$ (`GaussianPeriods`, `BasePeriods`, `TwistedPeriods`).
- **A nonconstant modular point map.** `BSDTwist.normalized_nonconstant_map` gives one nonzero normalization for the full $\Gamma_0(217152800)$-invariant complex elliptic point map, proves it nonconstant, and carries the Hecke-7 point trace.
- **Real structure.** A nonzero real period scale exists (`BSDReal.exists_real_scale`). Explicit determinant-one matrices with lower-left entry divisible by $217152800$ certify that complex conjugation fixes CM point 0 and exchanges points 1 and 2 (`CMConjMatrices`). The CM trace and principal CM point have unique real lifts (`RealDescent`).
- **Charts at every cusp.** A holomorphic elliptic logarithm and meromorphic $(X,Y)$ exist at every $\mathrm{SL}_2(\mathbb Z)$-translated rational cusp, with an exact point-map identity (`CuspPrimitiveCore`, `AllCuspPrimitive`, `BSDReal.normalized_real_cusp_map`). The next step is arithmetic descent of the map to a morphism of curves over $\mathbb Q$.

### Frobenius, auxiliary primes and Kummer detection

[`bsd-absolute-frobenius-local`](evidence/bsd-absolute-frobenius-local-20261204) (10 modules, 23 endpoints) · [`bsd-auxiliary-prime-full-vector`](evidence/bsd-auxiliary-prime-full-vector-20261204) (10 modules, 23 endpoints).

- **Absolute arithmetic Frobenius for arbitrary Galois extensions.** For every Galois extension $L/\mathbb Q$, possibly infinite, and every prime $P$ of $\mathcal O_L$, `BSDAbsolute.absolute_arithmetic_frobenius` produces an automorphism satisfying all Frobenius congruences at once. The proof uses compactness of the Krull topology and the finite intersection property, with no chosen lifts and no compatibility hypothesis.
- **Prescribed lifts and the residue field.** A prescribed unramified finite Frobenius lifts (`AbsolutePrescribed`). The residue field $\mathcal O_L/P$ is algebraically closed (`BSDAbsolute.residue_algClosed`), with exact localized Frobenius power identities (`BSDAbsolute.localized_frobenius`).
- **$p\equiv11$ (mod 12) read from $E_{2605}[3]$.** The 3-torsion coordinates $(x,y)$ and $(-x,iy)$, together with the two $x^2$ branches, produce $i$ and $\zeta_3$ directly (`BSDCyclo.torsion_controls_i`, `torsion_controls_zeta3`). Complex conjugation then forces $p\equiv3$ (mod 4) and $p\equiv2$ (mod 3), with **no Weil pairing and no Chebotarev** (`TorsionCyclo`, `CycloFrob`).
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

Every package contains its Lean sources, a per-module compiler log with transitive `#print axioms` output, a replay script, and SHA-256 manifests. "Endpoints" counts the distinct declarations with an axiom receipt in the package logs. Every one of those receipts lists only `propext`, `Classical.choice` and `Quot.sound`. Across the wider historical estate, 11,432 distinct names carry standard-axiom receipts; that count includes work outside BSD ([historical theorem index](docs/receipt-index/README.md)).

| Package | Modules | Endpoints | Headline theorem | Next step |
|---|---:|---:|---|---|
| [`bsd-e34-central-strike-20261203`](evidence/bsd-e34-central-strike-20261203) | 5 | 17 | `E34Lower.analytic_rank_ge_two` | Closed by the full-close package |
| [`bsd-e34-full-close-20261203`](evidence/bsd-e34-full-close-20261203) | 80 | 115 | `E34Cert.actual_E34_weakBSD` | Weak BSD for $E_{34}$ is closed; strong BSD for $E_{34}$ is the rank-two Wilder Problem |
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

**Replaying the strong-BSD proof.** From the openai/math `lean/` workspace, the [fire script](solve/strongbsd/fullbsd-20261221/tools/fire.sh) runs

```sh
lake env lean RS55a_fullBSD_Q.lean
```

and the kernel prints the 2 errors at the 2 named holes and the axiom report recorded in the [RS55a log](solve/strongbsd/fullbsd-20261221/whole-proof/restart/RS55a_fullBSD_Q.log). The run takes about 60 seconds. Every milestone in [`whole-proof/restart`](solve/strongbsd/fullbsd-20261221/whole-proof/restart) and the per-rank frame [`T46a_fullBSD_Q.lean`](solve/strongbsd/fullbsd-20261221/whole-proof/T46a_fullBSD_Q.lean) replay the same way. The [lemma lanes](solve/strongbsd/fullbsd-20261221/lemmas) compile on plain Mathlib `d13f23b7`. [`full_proof_distance.py`](solve/strongbsd/fullbsd-20261221/graph/full_proof_distance.py) turns any such log into the named-hole map.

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
| [Strong-BSD whole proof, 2026-12-21](solve/strongbsd/fullbsd-20261221) | The frozen statement, both proof frames with kernel logs, the lemma files, the obligation graph, the Wilder Problems, the live campaign records and the full day's archive |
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

- **The strong-BSD whole proof (2026-12-21)** stands on OpenAI's kernel-checked theorems in [openai/math](https://github.com/openai/math): the entire Hasse–Weil $L$-function and weak BSD over $\mathbb Q$ (`RADCOM.main`, `Rat.weakBSD`, 2026-12-19), finiteness of Sha (`Rat.finite_tateShafarevich`) and the independent points `RADCOM.independent`. TauCeti supplies Mordell–Weil (`fg_point_of_numberField`) and finite residue fields of completions. The statement and its definitions are FormalConjectures' (Google DeepMind). The characteristic-free Silverman VII.2.1 algebra began as a Gemini draft and was repaired to a kernel-checked proof inside `fullBSD_Q` over shots T30a–T36a. The chord-and-tangent reduction theory, the Tamagawa finiteness and the topology of $E(\mathbb Q_p)$ were built in this program over shots RS13–RS55, with the Obligation Master's topology lane. OpenAI's `RankCircuits.HW.Radial.nonzero` supplies the zero-free half-plane behind the positivity of the leading coefficient.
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
  title   = {Birch and Swinnerton-Dyer in Lean 4: strong BSD over $\mathbb{Q}$ to two kernel
             errors, and kernel-checked weak BSD at analytic rank two},
  year    = {2026},
  month   = dec,
  url     = {https://github.com/jaredwilder/weak-bsd-analytic-rank-two},
  note    = {Whole-theorem Lean proof of FormalConjectures' StrongBSD for every elliptic curve over
             $\mathbb{Q}$ at two kernel errors, at two named holes: the BSD leading-term formula
             itself and continuity of translation on $E(\mathbb{Q}_p)$;
             21 unconditional curve-specific weak-BSD theorems, six at analytic rank two
             (n = 34, 41, 137, 257, 313, 353)}
}

@misc{Wilder_StrongBSD_Q_2026,
  author       = {Wilder, Jared},
  title        = {Strong {B}irch--{S}winnerton-{D}yer over $\mathbb{Q}$ in {L}ean 4: the whole theorem
                  down to the leading-term formula},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/jaredwilder/weak-bsd-analytic-rank-two/tree/main/solve/strongbsd/fullbsd-20261221}},
  note         = {Lean v4.34.1, Mathlib d13f23b7; one open statement, the BSD formula
                  $L^{(r)}(E,1)/r! = \Omega\,\mathrm{Reg}\,|\text{Sha}|\prod c_p/|E_{\mathrm{tors}}|^2$,
                  and one local fact, continuity of translation on $E(\mathbb{Q}_p)$}
}
```

When you build on a specific theorem, cite its declaration name and the kernel log listed beside it in the [theorem table](#theorem-table) or the [curve register](docs/CURVE_RECEIPTS.md).
