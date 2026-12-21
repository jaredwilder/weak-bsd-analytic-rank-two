# Strong BSD over ℚ: the tower (vault 2026-12-11)

Inventor: **Jared Wilder**. Mordell–Weil over number fields comes from Michael Stoll's formal port
(mo271/formal-conjectures e58a03a), and the L-function definitions come from Mathlib.

This folder holds the 12-11 session's direct attack on the **full strong Birch and Swinnerton-Dyer
conjecture over ℚ**: rank equality, finiteness of Sha, and the exact leading coefficient. The target
statement is universal over every elliptic curve E/ℚ.

The rule here is the same as in the rest of this vault: a piece counts only when the Lean kernel accepts it
on its own, and the receipt is a `#print axioms` line.

## 1. The certified tower: 14 standalone declarations, 0 errors

`tower/Tower.lean` has one declaration per piece. None of them contains a named hole. The kernel output is in
`tower/Tower.log`, and every declaration prints only the three standard axioms,
`[propext, Classical.choice, Quot.sound]`.

| # | Declaration | What it says |
|---|---|---|
| T1 | `NumberField.StrongBSD`, `NumberField.bsdQuotient` | The strong-BSD target, with no unproved dependency. The FormalConjectures definitions are copied word for word, except that the Mordell–Weil instance is proved from Stoll's port instead of the upstream `sorry`'d `EllipticCurveRank.mordell_weil`. |
| T2 | `residueField_finite`, `residueField_card_isPrimePow` | Every p-adic completion of ℚ has a finite residue field whose size is a prime power. The ring of integers is homeomorphic to ℤ_p, hence compact, hence has a finite residue field. |
| T3 | `localEulerFactor_isMultiplicative`, `LFunction_isMultiplicative`, `LFunction_one` | Every local Euler factor is multiplicative, the global L-function (an Euler product) is multiplicative, and a₁ = 1. |
| T4 | `twisted_isMultiplicative` | n ↦ aₙ n⁻ᶻ is a multiplicative arithmetic function, for every z. |
| T5 | `coeff_one_inv`, `abs_local_ap_le` | **\|aₚ\| ≤ q at every prime, for every curve, at good and bad reduction.** At good reduction, 1 ≤ #Ẽ(𝔽_q) ≤ 2q+1: the reduced points inject into the point at infinity plus the affine solutions, and over each x the equation is a monic quadratic in y with at most 2 roots. |
| T6 | `prime_power_growth`, `two_pow_mul_le_sq` | Any sequence obeying the local three-term recurrence c_{j+2} = a·c_{j+1} − ε·p·c_j, with \|a\| ≤ p and ε ∈ {0,1}, satisfies \|c_j\| ≤ 2ʲpʲ ≤ (pʲ)². (The older (j+1)pʲ bound is too weak to carry through the induction; the 2ʲpʲ bound works.) |
| T7 | `torsion_finite` | E(ℚ)_tors is finite. ℤ is Noetherian, E(ℚ) is finitely generated, and the torsion is finitely generated and all torsion. |
| T8 | `order_top_everywhere` | Identity theorem: a function meromorphic on ℂ with infinite order at one point has infinite order everywhere. |
| T9 | `residueField_card_eq`, `residueField_card_symm` | The residue field at P has **exactly p elements**, p the rational prime under P (via 𝒪_P ≅ ℤ_p and ℤ_p/p ≅ ℤ/p). |
| T10 | `conv_prime_pow`, `prod_vanish`, `ofPowerSeries_vanish`, `LFunction_prime_pow` | **a_{pᵏ} equals the k-th coefficient of the local series at the prime over p.** Read off Mathlib's Euler product: the factors at other primes vanish on multiples of p, so only the factor at P survives at pᵏ. |
| T11 | `invOfUnit_recurrence`, `local_recurrence` | **The local three-term recurrence:** c_{k+2} = c₁·c_{k+1} − ε·q·c_k, with ε = 1 at good reduction and ε = 0 at bad reduction. It comes from φ·φ⁻¹ = 1 for a local polynomial of degree ≤ 2. |

| T12 | `abs_LFunction_prime_pow_le`, `abs_LFunction_le_sq`, `LSeriesSummable_of_three_lt`, `abscissa_le_three` | **\|aₙ\| ≤ n² for every n**, so the L-series of every E/ℚ converges absolutely for Re s > 3. |
| T13 | `LSeries_not_eventually_zero` | L(E, x) is not eventually zero as real x → ∞, because it tends to a₁ = 1 (Mathlib's `LSeries_eventually_eq_zero_iff'`). |
| T14 | `order_ne_top` | **Every meromorphic continuation of L(E, s) has finite order at s = 1.** If the order were infinite, the identity theorem would kill L everywhere; continuity on the convergence half-plane would then force L(E, x) = 0 for all real x > 3, contradicting T13. |

| T15 | `naiveHeight_eq_mw`, `naive_parallelogram`, `dup_bound`, `tate_step`, `canonical_spec`, `canonicalHeight_nonneg` | **The canonical height exists.** FormalConjectures' `canonicalHeight` (a `limUnder` of h(2ⁿP)/4ⁿ) is a real limit, ≥ 0, and within a constant of the naive height (Tate telescoping on Stoll's approximate parallelogram law). |
| T16 | `canonical_parallelogram`, `canonicalHeight_zero`, `canonicalHeight_neg`, `canonicalHeight_nsmul`, `torsion_of_canonicalHeight_eq_zero` | **The exact parallelogram law**, ĥ(−P) = ĥ(P), ĥ(nP) = n²ĥ(P), and **ĥ(P) = 0 ⇒ P is torsion** (Northcott). |
| T17 | `canonical_three`, `neronTate_add_left`, `neronTate_add_right`, `neronTate_comm`, `neronTate_self` | **The Néron–Tate pairing is symmetric and bilinear**, with ⟨P, P⟩ = ĥ(P). This is the pairing whose Gram determinant is the regulator. |

| T18 | `neronTate_sum_left`, `canonical_lincomb`, `quad_shift`, `quad_bound`, `regulator_ne_zero` | **The regulator of every elliptic curve over ℚ is nonzero.** ĥ(Σ vᵢPᵢ) = vᵀGv for integer v. If det G = 0, take a null vector w; the lattice points Σ round(t·wᵢ)Pᵢ then have canonical height ≤ Σ\|Gᵢⱼ\| for every t, so Northcott leaves only finitely many. But they are pairwise distinct once t is spaced by 2/\|w_{i₀}\|. This needs no positivity argument. |

| T19 | `minimalDiscriminant_ne_bot`, `disc_factor_pos`, `psi2Sq_pos_eventually`, `realPeriod_pos`, `period_ne_zero_of_integrable` | **Period ≠ 0, given integrability of the real-period integrand.** The minimal discriminant ideal is nonzero, so the discriminant factor is positive. ℚ has one infinite place, and it is real. The real period 2∫dx/√F is positive once integrable, because F > 0 on a half-line. The integrability itself is the one input left open. |

| T20 | `rpow_neg_half_of_neg`, `abs_rpow_neg_half_le`, `intervalIntegrable_sub_rpow`, `intervalIntegrable_rsub_rpow`, `three_prod_bound`, `psi2Sq_three_roots`, `rpow_neg_half_nonneg`, `inv_sqrt_eq_rpow`, `psi2Sq_tails`, `realPeriodIntegrand_integrable`, `period_ne_zero` | **1/√F is integrable on ℝ, and the period of every elliptic curve over ℚ is nonzero.** Over ℂ, F = 4(x−r₁)(x−r₂)(x−r₃) with distinct roots (Mathlib's cubic discriminant, Δ ≠ 0). Within δ/2 of one root the other two factors stay ≥ δ/2, so 1/√F ≤ δ⁻¹·(const + Σ\|x − Re rᵢ\|^(-1/2)) on a bounded interval. Beyond that, 1/√F ≤ x^(-3/2) on the right, and the integrand is 0 on the left, where F < 0. |

62 declarations, 0 errors (`tower/Tower.log`).

To reproduce on a FormalConjectures checkout (pin in `deps/FC_SHA.txt`, toolchain and manifest in
`deps/box_sources/`, with the Stoll port under `deps/box_sources/FormalConjecturesForMathlib/...`):

```
lake env lean solve/strongbsd/tower/Tower.lean
```

## 2. The whole proof: `frozen/FROZEN2_fullBSD_Q.lean`

The theorem text is character-identical to the frozen statement:
`theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`.
It was re-frozen on 12-11 against the sorry-free T1 target, with the operator's approval. The last kernel fire
is `frozen/logs/fz89.log` (it imports `Tower`). The file is **not CLEAN**.

**Closed inside the theorem** (fz89):
- finite order of vanishing at s = 1 (T14);
- regulator ≠ 0 (T18);
- period ≠ 0 (T19, T20);
- finite torsion and the denominator.

Two of the remaining holes are known theorems that still need formalizing:
- `selmer_N_finite`: Sha[N] embeds in the finite N-Selmer group;
- the upstream continuation, which follows from modularity.

The rest is the conjecture itself: rank equality, a uniform exponent for Sha, and the leading identity.

**The analytic side inside the theorem has no holes left.** As of fz86 the theorem gets a finite order of
vanishing at s = 1 from T14. That replaced the longer Euler-product logarithm route and its two holes; the
older route is kept in the git history and in the S-series. What remains is upstream continuation plus the
arithmetic core.

The open obligations at fz89 are listed below. They are taken from the source, not from the error list, for
the reason in §3: `sha_uniform_exponent` is an `obtain … := ?x` hole and is again missing from the error list.

| Obligation | Where | Kind |
|---|---|---|
| `HasseWeil.exists_hasMeromorphicContinuation` | upstream FormalConjectures | Prints `sorryAx` upstream. Over ℚ it follows from modularity, which is not yet formalized. |
| `order_le_rank_euler_system`, `rank_le_order_regulator` | FROZEN2 order branch | Analytic rank = algebraic rank, in both directions. |
| `sha_uniform_exponent`, `selmer_N_finite` | FROZEN2 Sha branch | Finiteness of Sha. Finite Sha[n] for each n does not imply finite Sha (ℚ/ℤ is a counterexample); a uniform exponent is the real input. |
| `bsd_leading_identity` | FROZEN2 leading branch | The BSD leading-coefficient identity. |

`selmer_N_finite` (finite Sha[N], via the N-Selmer group) is established mathematics. Rank equality, a
uniform exponent for Sha, and the leading identity are the conjecture itself.

### The Sha[N] route (`selmer_N_finite`): what has to be built first

FormalConjectures defines Sha as a subgroup of the **continuous** cohomology H¹(G_ℚ, E(ℚ̄)) (discrete
module). A class is in Sha when its restriction to each completion's absolute Galois group, acting on the
same module, vanishes. Checked against the pinned Mathlib on 12-11: its continuous cohomology currently
provides the resolution, the cochain complex, functoriality and the H⁰ isomorphism. It does **not** provide
an H¹-cocycle description, long exact sequences, inflation–restriction or the Kummer sequence. Mathlib does
have finiteness of number fields of bounded discriminant (Hermite–Minkowski).

So `selmer_N_finite` is a construction campaign, in this order:
1. H¹ ≅ continuous crossed homomorphisms modulo principal ones;
2. the Kummer map E(ℚ)/N → H¹(G_ℚ, E[N]), and the injection Sha[N] ↪ (classes unramified outside S);
3. finiteness of the unramified-outside-S classes, via Hermite–Minkowski.

Stoll's explicit 2-descent (in `deps/`) proves the finite target for N = 2 without cohomology. Bridging it to
the cohomological Sha is part of step 2.

**Step 1 is done** (`sha/ShaH1.lean`, `sha/ShaH1.log`: 7 declarations, 0 errors, standard axioms only),
for any topological group G and any continuous representation X:
- `d1_apply`: the degree-1 differential of Mathlib's homogeneous complex is
  (dΦ)(x)(y)(z) = Φ(y)(z) − Φ(x)(z) + Φ(x)(y);
- `mem_ker_d1_iff`, `cochain1_invariant`: 1-cocycles in plain terms (cocycle identity, G-invariance);
- `kerD1Equiv`: **degree-1 cocycles ≃ₗ continuous crossed homomorphisms** f(gh) = f(g) + g·f(h), via Φ ↦ Φ(1);
- `mem_range_d0_iff`: **a cocycle is a coboundary iff its crossed homomorphism is principal**, f(g) = g·m − m.

**Step 2, first pieces** (`sha/ShaKummer2.lean`, `sha/ShaKummer2.log`: 5 declarations, 0 errors; the Kummer
algebra uses only `propext`):
- `exists_two_smul_eq`: **every point of an elliptic curve over an algebraically closed field is twice a
  point.** Solve the quartic N(x) = x₀·D(x), then the Weierstrass quadratic. Coprimality of N and D rules out
  a 2-torsion root, and the sign of y is fixed at the end.
- `kummer_crossed`, `kummer_add`, `kummer_torsion`, `kummer_principal_iff`: for any group acting on an
  abelian group, σ ↦ σQ − Q is an additive crossed homomorphism into M[N]. It is principal inside M[N]
  **iff** P is N times an invariant point. This is the injectivity of E(K)/N → H¹(G_K, E[N]).

- `lift_torsion`, `lift_torsion_crossed`: if N·f is the principal crossed homomorphism of m and m = N·m',
  then f minus the principal crossed homomorphism of m' is still crossed and takes values in M[N]. For
  N = 2, `exists_two_smul_eq` supplies m' in E(K̄).

**Step 2b** (`sha/ShaH1Class.lean`, `sha/ShaH1Class.log`: 5 declarations, 0 errors, standard axioms only).
FormalConjectures' Sha sits in the abstract homology object `continuousCohomology 1 A`. Reusing Mathlib's
explicit kernel/cokernel homology data for topological modules:
- `classOf`: the H¹ class of a degree-1 cocycle;
- `classOf_surjective`: every class comes from a cocycle;
- `classOf_eq_zero_iff`: a class is zero iff its cocycle is a coboundary;
- `classOf_add`, `classOf_nsmul`: the class map is additive.

**Step 2c** (`sha/ShaJoin.lean`, `sha/ShaJoin.log`: 7 declarations, 0 errors). The short complex is taken with
explicit indices `sc' 0 1 2`, so its maps are literally `d 0 1` and `d 1 2`, joined to step 1:
- `classOfCrossed_surjective`: **every H¹ class is the class of a continuous crossed homomorphism**;
- `classOfCrossed_eq_zero_iff`: **the class is zero iff the crossed homomorphism is principal**;
- `classOfCrossed_sub`, `classOfCrossed_nsmul`: additivity;
- `torsion_class_lift`: given N-divisibility and continuous orbit maps, **every N-torsion H¹ class is the
  class of an M[N]-valued crossed homomorphism**.

**Step 2d** (`sha/ShaOrbit.lean`, `sha/ShaOrbit.log`: 3 declarations, 0 errors), for FormalConjectures'
Galois module `galoisRepresentation`:
- `stabilizer_open`, `orbit_continuous`: σ ↦ σ(P) is continuous for every point of E(K̄). σ fixes P
  whenever it fixes the finite extension K(x, y), whose fixing subgroup is open in the Krull topology.
- `two_torsion_class_lift`: **every 2-torsion H¹ class of E(K̄) is the class of a continuous crossed
  homomorphism with values in E[2].**

Measured along the way: the file has to use `open scoped Classical`. FormalConjectures builds the Galois
module with classical decidable equality, and point addition depends on that instance.

**Next for Sha[2]:** the local conditions (classes in Sha restrict to zero at every place) and finiteness
of the resulting E[2]-valued classes. That means bounding them to extensions unramified outside 2Δ∞, then
Hermite–Minkowski.

What blocks odd N: Mathlib defines the division polynomials but does not yet prove x(nP) = Φₙ/Ψₙ² (an
open TODO in Mathlib). N-divisibility of E(K̄) for odd N needs that formula first. The 2-part goes ahead
now; the odd part is an infrastructure build of its own.

## 3. Measurement warning (HoleProbe, again)

Elaborating a named hole (`?x`) inside a nested `have … := by …` or `obtain … := ?x` can be **silent**: at fz82
the kernel's error list does not show `euler_coeff_at_prime` or `local_euler_recurrence`. The same effect was
found on 12-04 (`solve/gapiso/whole/HoleProbe.lean`).

So the whole-proof error count is not the frontier. The frontier is the source-level obligation list above,
and a piece counts as done only when it stands alone in `tower/`.

## 4. What else is here

- `s-series/`: S1–S78, the first strong-BSD track (`S78.lean` is the newest), with kernel outputs. It
  includes an explicit residue-map proof that the residue field is 𝓞/p (S78 l.23–145), a second route
  alongside T2's compactness proof. It also has the canonical-height / Néron–Tate work and the Sha cohomology
  outline. Those are open drafts, not certified results.
- `frozen/`: the first freeze (`FROZEN_fullBSD_Q.lean`), FROZEN2, the axiom probes and every fz kernel log
  (fz2 is the definition-level axiom audit of T1).
- `deps/`: `Pre.lean` (the inherited library: heights, Dedekind/Selmer, explicit 2-descent, Mordell–Weil,
  and the E5 bank; its E5 section has unfinished historical declarations), the box's Mordell–Weil port
  sources, the FormalConjectures pin and the fire scripts.
- `reviews/`: two outside reads of this session, a three-pass review and a source excavation of every
  declaration and obligation. They are kept as written, and they are inventories, not proofs.
- `MANIFEST.sha256`: a hash of every file in this folder.
