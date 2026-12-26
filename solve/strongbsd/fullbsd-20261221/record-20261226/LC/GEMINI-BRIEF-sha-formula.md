# Brief for an outside mathematician-model: ideas wanted on the last goal of a Lean proof of strong BSD over Q

You are being asked for IDEAS, not for a verdict. Give routes, lemmas, references and attack orders. Bold and
specific beats cautious and general. Every idea you give will be written in Lean 4 and fired at the kernel, so being
wrong costs one compile and being timid costs the proof.

## 1. The theorem (frozen statement, Lean 4 + Mathlib)

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E

def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

def bsdQuotient : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def HasMeromorphicContinuation (E) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

The definitions are the faithful ones:
- `period` = (|N(Δ)| / minimal discriminant norm)^(1/12) × real period, real period = 2 ∫ dx / sqrt(Ψ₂²(x)) over ℝ.
- `regulator` = |det| of the Néron–Tate Gram matrix of a basis of E(ℚ) / torsion (canonical height via the 2^n limit).
- `tamagawaProduct` = product over finite places of #( E(K_v) / E_0(K_v) ) on the minimal integral model.
- `tateShafarevich` = classes in continuous H¹(Gal(ℚ̄/ℚ), E(ℚ̄)) (discrete module) that die at every place.
- The L-function is the Hasse–Weil Euler product with Mathlib's local factors (minimal model at each prime).

## 2. Where the proof stands (all kernel-checked, standard axioms only)

A 7,400-line Lean file compiles with exactly ONE unsolved goal. Everything else below is proved in that file or in
the library it imports:

- Modularity for every E/ℚ; analytic continuation; L(s) real on the real axis; no zeros right of Re s = 3/2.
- **Weak BSD for every E/ℚ: ord_{s=1} L = rank E(ℚ)** (library theorem, all ranks).
- **Sha(E/ℚ) is finite for every E/ℚ** (library theorem).
- Mordell–Weil; regulator > 0; period > 0; Tamagawa product > 0; torsion order > 0.
- Rank 0: L(E,1) / period is a RATIONAL number (this session: the library's rational period comparison between the
  newform's modular symbols and the curve's algebraic period frame, plus a calibration of that frame against the
  curve's Weierstrass lattice; real period = 1 or 2 times the smallest positive real lattice period).
- Rank 0: at rank 0 the regulator is 1 and L(1) equals the real part of the modular symbol {0, i∞} = {S}_f of the
  newform f of E (period link).
- Manin's Hecke trick is available in the file: the symbol {S}_f is expressed through symbols of Γ0(N) loops.
- Rank 1: L'(1) is real. Positive rank: regulator = Gram determinant of chosen independent points / index².

**The one goal left** (r = rank, every rank at once):

```lean
⊢ ↑(Nat.card ↥E.tateShafarevich) =
    (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re * ↑(Nat.card ↥(AddCommGroup.torsion E.Point)) ^ 2 /
      (↑(Module.finrank ℤ E.Point).factorial * (period E * Affine.Point.regulator E) *
        ↑(toProjective E).tamagawaProduct)
```

i.e. `|Sha| = Re L^(r)(1) · |tors|² / (r! · Ω · Reg · ∏c_p)`. Equivalent kernel-checked forms already in hand:
two bounds (`|Sha| ≤ V`, `V ≤ |Sha|`); "V is a natural number n and n = |Sha|"; at rank 0, with t = L(E,1)/Ω ∈ ℚ,
"den(t) divides |tors|²" plus "t·|tors|² = |Sha|·∏c_p"; at rank 0, equal p-adic valuations at each of the finitely
many primes dividing num(t)·den(t)·num(q)·den(q), q = |Sha|·∏c_p / |tors|².

## 3. What the library holds and does not hold (measured, not remembered)

The formal library is very large (235,000 Lean source files; folders BSD 11,816 files, RankCircuits 4,691,
EllipticRank 2,124, ShaFiniteness 1,155). Source-level search of those four folders plus the Sha cohomology folder:

| searched for | files |
|---|---|
| regulator / Néron–Tate / canonical height | 0 |
| Tamagawa / component group | 0 |
| trailing coefficient / leading coefficient / derivative of L at 1 | 0 |
| Selmer | 0 |
| statements about the SIZE of Sha | 0 |
| Cassels–Tate / isogeny invariance of the BSD quotient | 0 |
| p-adic valuations | 13 (none about L-values) |
| Iwasawa main conjecture / Kato / Kolyvagin / Heegner / Gross–Zagier / Euler system (name index, whole library) | 0 |

So the library proves rank = analytic rank and finiteness of Sha for ALL curves WITHOUT heights, Selmer groups,
Heegner points or Euler systems in its statements. Its proofs go through objects with names like RADCOM,
RankCircuits (Analytic/HW/Radial, LT/Arch/Iwasawa = Iwasawa DECOMPOSITION, Haar volumes), EllipticRank (Arithmetic,
Upper, Lower), ShaFiniteness (Galois H¹, Push, Layout, WProd, Blocks, Levels, Descent, Adelic, Twist). I have not
yet read how those proofs work. Elsewhere the library has: Transcendence/MixedTate/Twists (rational comparison of
periods of a curve and of its newform, quadratic twists), IteratedPeriods (elliptic cohomology calibration, Legendre
markings), PadicLogarithms (Leopoldt, Gross, Gross–Kuzmin, p-adic four exponentials), Modularity (Galois
representations, local Langlands pieces, Chebotarev).

## 4. Routes I see, with their status (tell me which are wrong, which are best, and what I am missing)

1. **Denominator half at rank 0 by Manin's trick.** For a prime ℓ ∤ N, (1 + ℓ − a_ℓ)·{0,i∞}_f is a sum of symbols
   of Γ0(N) loops, each a rational multiple of the real period. Push the rational comparison to an INTEGRAL one
   (symbols of loops land in a lattice commensurable with the curve's lattice, index = Manin constant) to get
   den(L(E,1)/Ω) | 2·c·gcd_ℓ(1+ℓ−a_ℓ), then relate that gcd to |E(ℚ)_tors|. Target: `t.den ∣ |tors|²` for all E.
   Not started. Is the bound with |tors|² true as stated for every E/ℚ (Manin constant, the factor 2, primes 2, 3)?
2. **Isogeny invariance (Cassels).** Prove the BSD quotient is invariant under ℚ-isogeny in this formal setting, then
   work on the optimal curve of the isogeny class (Manin constant conjecturally 1). Nothing formalised.
3. **Read the library's own rank proof and extend it to the leading coefficient.** A proof of ord = rank in every
   rank must compare the Taylor expansion of L at 1 with the Mordell–Weil group somehow. If it constructs an explicit
   object whose non-vanishing gives the order, the same object may compute the leading coefficient up to a unit.
   Not started; this is where I would most like your guess about what kind of argument that could be.
4. **Read the library's Sha finiteness proof for a BOUND.** A finiteness proof usually bounds something. If it
   embeds Sha in a group whose order is controlled by an L-value index, one of the two bounds may be nearby.
5. **p-part at good ordinary p via the classical chain** (Kato's divisibility + Skinner–Urban). Formalisation cost is
   enormous and it still leaves bad primes, p = 2, supersingular and Eisenstein primes, and all ranks ≥ 2.
6. **Rank 1 via Gross–Zagier + Kolyvagin**, same remark; nothing in the library.
7. **p-adic route:** p-adic L-function from the now kernel-proved rationality of modular symbols (Mazur–Tate
   measure), p-adic BSD, then back. The library has p-adic logarithm machinery but no p-adic L-functions.
8. **Visibility / congruences:** transfer the formula along congruences between newforms from curves where it is
   known. Needs a base case and a transfer theorem; neither exists formally.
9. **Squareness and parity checks:** |Sha| is a square (Cassels–Tate pairing); use as a consistency test of any
   candidate bound, not as a proof.

## 5. What I want from you

Answer each numbered question separately. For every idea give: (a) the statement to prove, as precisely as you can;
(b) why it should be true and under which hypotheses it is a known theorem (author, year); (c) the dependency chain
down to things listed in section 2; (d) the first lemma you would fire at the kernel; (e) your honest probability
that it closes its target for ALL curves.

1. Route 1: what is the sharpest unconditional theorem on the denominator of L(E,1)/Ω⁺ for every E/ℚ? Exact
   statement, with the roles of the Manin constant, torsion, the real-components factor, and the primes 2 and 3.
   Give the proof skeleton through modular symbols.
2. Is there ANY unconditional result, valid for every E/ℚ of analytic rank 0, giving one of the two bounds
   `|Sha|·∏c_p ≤ t·|tors|²` or `≥`? If only divisibility at almost all primes, state it exactly.
3. The library proves weak BSD in all ranks and Sha finite for all curves with no heights or Selmer groups in sight.
   What proof architectures could do that, and for each, what would its natural by-product be for the leading
   coefficient or for |Sha|? Give me things to search for in 20,000 files (definition shapes, invariants, typical
   lemma statements).
4. For rank ≥ 2 nothing classical reaches the leading term. Give your three wildest routes that use ONLY what
   section 2 lists plus the library families named in section 3.
5. What is the cheapest chain of formalisable statements that yields the full formula for rank 0, and where exactly
   does each step need p ≠ 2, good reduction, ordinary, or residually irreducible? List the exceptional cases that
   remain and one idea for each.
6. Isogeny invariance: is there a proof of invariance of the BSD quotient that avoids Tate's global duality (so it
   is short to formalise)? If not, which pieces of duality are the minimum?
7. Anything I have not listed: reformulations (equivariant, Bloch–Kato, Tamagawa-number form), function-field
   analogies that transfer, or a way to turn "Sha finite + weak BSD for E and all its quadratic twists" into
   leading-term information by a counting or averaging argument.

Format: one section per question, short paragraphs, statements in LaTeX or Lean-like notation, references with
author and year. End with a ranked list of the five shots you would fire first.
