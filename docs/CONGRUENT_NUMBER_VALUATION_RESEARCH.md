# Congruent-number curves: 2-adic valuation dynamics and rank descent

**Recovered branch:** `S12.lean`, December 12 strong-BSD session archive.  
**Original source SHA-256:** `f6cf0779572d65dbb0a670413fec515a9c7ac9aa31a1110e3b2e1ee2dee058a6`  
**Archived compiler output SHA-256:** `c39bd04edc1a9f4f700b1e202b4d9b0aae12882cfeb47556946d53d5e755ffad`

The BSD front page already presents the complete E5 weak-BSD theorem. This companion branch contains a different, reusable mathematical argument: a general 2-adic doubling law, an explicit infinite-order rational point proof, and a finitely generated abelian-group bound that feeds 2-descent. These were previously recovered in the research inventory but not given their own navigable mathematical treatment in the repository.

## 1. General 2-adic doubling theorem

For a congruent-number curve

```math
E_n: y^2=x^3-n^2x,
```

the source proves the doubling-coordinate valuation identity when `n ≠ 0`, `v₂(n)=0`, `y ≠ 0`, and `v₂(x)<0`:

```math
v_2(x(2P))=v_2(x(P))-2.
```

Exact source declaration at **`S12.lean:3307–3331`**:

```lean
theorem dbl_v2' (n x y : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : padicValRat 2 x < 0) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) = padicValRat 2 x - 2 := by
```

The proof uses the duplication formula and a non-Archimedean strict-minimum valuation argument. It tracks exact valuation changes; numerical experiments are not substituted for the theorem.

## 2. Explicit rational point of infinite order

For

```math
E_5:y^2=x^3-25x,\qquad P=(-4,6),
```

the `E5R` namespace at **`S12.lean:3333–3453`** constructs nonsingular points for every successive doubling and proves:

```math
v_2\left(x(2^{k+1}P)\right)=-4-2k.
```

Because these valuations are different for different `k`, the sequence of multiples cannot be periodic; the proof uses a finite-order pigeonhole contradiction, obtaining

```lean
E5R.not_torsion : ¬ IsOfFinAddOrder E5R.P
E5R.rank_pos : 1 ≤ Module.finrank ℤ E5R.E.Point
```

That is a constructive, valuation-theoretic lower rank argument, useful outside the existing analytic weak-BSD closure.

## 3. General abelian-group descent inequality

The `B1` namespace at **`S12.lean:3790–3941`** constructs a general finite-generation argument:

```lean
theorem two_pow_finrank_mul_card_le (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤
      Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
```

This relates rational 2-torsion to the mod-two quotient and Mordell–Weil rank. The source combines it with an eight-class E5 descent bound to approach an exact rank-one statement. It is an algebraic bridge, not merely a specialized numerical estimate.

## Evidence, reconstruction and scope

The original `S12.lean`, `S12.kernel.out` and `S12_tail.lean` are preserved together in the **`BSD_FIFTH_PASS_CONGRUENT_NUMBER_VALUATION_PACKAGE.zip`** recovery attachment, SHA-256

```text
51f7bb67f427e2f674dd7aa992d3865d80ef63059d2dc7fbb1d51f95ae11ed76
```

The recovery ZIP was checked with `ZipFile.testzip()` and source bytes verified against their original archive records. The S12 parent compilation has later errors in the strong-BSD branches and explicitly `sorry`-bearing E5 upper-rank/analytic auxiliary declarations after line 3457. Its end-of-file `fullBSD_Q` axiom report contains `sorryAx`; it is not an axiom certificate for these earlier individual lemmas. The complete proof bodies above remain preserved as independently extractable mathematics, with individual transitive replays to be recorded separately.

For the independently recorded unconditional E5 weak-BSD theorem, use the [final E5 source and compiler receipt](../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) and the [curve register](CURVE_RECEIPTS.md). For the recovered elliptic polynomial-multiplication modules, use the [fifth-pass source audit](FIFTH_PASS_2026-12-12.md).

**Research classification:** Exact local proof bodies / independently extractable general lemmas, carried with original parent diagnostics. This branch is included for its mathematical content and reuse, without confusing its parent file with the separately kernel-receipted E5 closure.
