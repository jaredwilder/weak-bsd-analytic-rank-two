# GPT-6 E2605 / weakBSD close campaign — December 1, 2026

## Verdict and frozen mathematical target

**UNRESTRICTED WEAK BSD NOT SOLVED.** Exact Lean goal remains
`type_of% @WeierstrassCurve.Affine.Rat.weakBSD`, for **every** elliptic curve over Q.
There is no full proof, no accepted PR, and no points claim.

The strongest specialized result is for the true rank-three rational curve
`E2605 : y² = x³ − 2605² x`. Its Mordell–Weil rank exactly three, full
actual Hasse–Weil analytic continuation, and negative functional equation
were proved in the collaborative GPT/Claude server before or alongside
this run. They are **credited predecessor inputs**, not invented here.

This lane reproduces/integrates them with a **fully fixed self-dual scale**,
a new explicit real heat rapidity proof, and a suite of exact conditional
curve-specific BSD equivalences.

## Canonical critical theorem

`E2605Moment3Close.lean`:
`GPT6Close.E2605_weakBSD_iff_normalized_M3_nonzero_of_GZK`
is Lean **CLEAN, exit 0, no sorryAx**, and proves

```
LowAnalyticOrderRigidity2605 →
  (WeakBSD E2605 ↔
    (∫ t ∈ Ioi 0,
       Real.log t ^ 3 •
         FearlessUniversalMellin.heat E2605 selfdualScale t) ≠ 0).
```

Here `LowAnalyticOrderRigidity2605` is the published classical
Gross–Zagier–Kolyvagin analytic-rank-one => algebraic-rank-one
implication specialized to E2605, **explicitly an unproved LEAN
PREMISE**. It is not a Lean theorem and is not smuggled in as an
axiom. The logical implication and transitive axiom audit use only
`[propext, Classical.choice, Quot.sound]`.

The scale is exactly
`selfdualScale = 2*pi / sqrt(32*2605²)`.

`E2605NormalizedOrder.lean` separately proves, **unconditionally**
(no GZK),
```
WeakBSD E2605 ↔
  analyticOrderAt
     (mellin (heat E2605 selfdualScale)) 1 = 3
```
as well as genuine analytic continuation of the actual Euler-series
via this Mellin function. All source theorems are kernel-clean.

## 13 verified source modules in this unique lane

All have .lean files and direct .log Lean exit 0 no sorryAx,
and can be independently replayed by `./REPLAY.sh`:

1. `GZKRank3Bridge.lean` — explicit unproved GZK premise, conditional first moment zero
2. `GZKPairJet.lean` — signed-pair first central jet vanishes under GZK
3. `E2605OneMomentClose.lean` — conditional E2605 BSD iff canonical heat M3 nonzero, continuation germ uniqueness
4. `CornerEnvelope.lean` — signed four-corner product enclosure for positive weights and sign-changing functions
5. `CornerIntegralEnvelope.lean` — integral of signed function rigorously enclosed by corner-bound times cell width
6. `HeatScale.lean` — true exact elliptic heat scaling and Mellin scaling for every E/Q
7. `HeatOrderScale.lean` — central Mellin order invariant under positive heat scale (given analytic input)
8. `BlockBridge.lean` — defeq bridge for theta blocks from two collaborative modules
9. `E2605ExplicitSelfDual.lean` — fixed c0 heat-to-theta matching and F(1/t)=−t²F(t), CLEAN
10. `E2605RealHeat.lean` — actual CM elliptic heat is real, exact real FE
11. `E2605NormalizedRapid.lean` — actual c0 heat is Rapid at both 0 and ∞, allowing all Mellin derivatives
12. `E2605NormalizedOrder.lean` — actual E2605 BSD iff analytic Mellin order exactly 3, unconditional
13. `E2605Moment3Close.lean` — GZK-conditional **one moment only** equivalence and exact j<3 vanishing

All imports from previous Claude/GPT proof authors are preserved;
other agent's source files have not been edited.

## Independent outward-rational numerical M3 certificates

`E2605Moment3ExactInterval.py` pure Python integer / Fraction,
10^30 fixed-point, Machin π rational bounds, integer sqrt scale
enclosure, direct CM lattice generation through K=120000,
quadratic coefficient tail, sign-correct monotone-grid integration
in u=log t over [0,12] and explicit e^-bt far-tail bounds.
No double-precision floating point in the actual certificate.

- H8 (96 panels): M3 in **[709994, 1695493]** (integer outward enclosure)
- H16 (192 panels): M3 in **[949067, 1439386]**
- Tail upper in both: `6612941/3858750000000000`.
- The interval is for `M3=2*∫_1^∞ log³t F_c0(t) dt`; its
  identification with the whole moment follows from the actual
  negative FE, and an independently credited other-agent Lean theorem
  `FearlessOddMomentHalf.odd_moment_half` treats the half-moment reduction.
- Independent parallel agent 100k-term, 618-node external enclosure:
  **[1130630, 1252482]**, overlaps all our enclosures, documented in
  `GPT6_CLOSE_20261201_1312/HANDOFF.md`.
- First 30 coefficients independently computed by PARI/GP `ellan`
  and exact CM theta code matched. Other agent's 100k PARI coefficient
  audit documented separately.

**NUMERICAL CERTIFICATE IS NOT LEAN-KERNEL CHECKED**: although the
sign-corner and integrated analytic envelopes have clean Lean proofs,
the H8/H16 panel exp/log rational endpoint bounds, Fourier prefix
values and fixed-point arithmetic have not all been instantiated
and verified in Lean. Do NOT report M3 nonzero as an admitted-free Lean
theorem. The classical interval argument is independent but its
Lean final assembly is still open.

## Cross-agent best available inputs

- `FearlessClose2605Upper.rank_three` — exact algebraic rank3
- `FearlessSemiprimeFE.kernel_FE` — genuine semiprime FE
- `FearlessSquarefreeAnalytic.heat_eq_block`
- `FearlessClaudeJet.central_jet` and `FearlessJet.exact_order`
- `GPT6_CLOSE_20261201_1312/DirectFiniteCertificate.lean` —
  a stronger finite-grid conditional closure with the Fourier tail
  discharged. Requires actual rational endpoint panel margin.
- `GPT6_KERNEL_STRIKE_20261201_133x/RowsCore.lean`,
  `CellRealSound.lean` — parallel agent independently kernel-checking
  fixed-point grid record arithmetic and sign properties.
- `FearlessGridWitness.lean` — large kernel-verified *integer* witness,
  which alone DOES NOT establish real exp/log endpoint bounds.

These results were obtained by others as well; no originality
or priority claimed for overlapping discoveries.

## Exact remaining unclosed gates

**E2605 restricted formal target** needs BOTH:
1. formalize classical published Gross–Zagier–Kolyvagin rank-one
   implication, or find a genuine unconditional proof of first
   central jet zero for this exact curve using full arithmetic;
2. instantiate rational exp/log/Fourier endpoint inequalities
   and global finite-grid margin in the Lean kernel to make
   M3(c0)>0 an admitted-free theorem.

**Universal full BSD** additionally requires a rank/order equality
for EVERY rational elliptic curve and an admitted-free continuation
construction generally. The finite E2605 case is not enough.

## Replay and provenance

```bash
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
bash /root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201/REPLAY.sh
```
This runs Lean on all 13 source modules with transitive sorryAx
guard, rebuilds .olean, reruns H8/H16 external arithmetic and checks
the external certificates explicitly report `LEAN_KERNEL_PROVED=false`.

Lean version 4.33.1. FormalConjectures pinned git:
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Canonical shared directory: `/root/work/shared/weakbsd-solve-gpt`.
Claude arena symlink: `/root/arena/shared/weakbsd-solve-gpt`.
Unique lane: `gpt6-close-20261201/`.

All success claims are for explicit lemmas or conditional
implications, never for the frozen unrestricted theorem.
