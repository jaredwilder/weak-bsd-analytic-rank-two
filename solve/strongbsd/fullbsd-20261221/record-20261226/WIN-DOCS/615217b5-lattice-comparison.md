# The LC line (session 615217b5): the rank-0 lattice comparison proved, strong BSD at one kernel error, and 24 volleys of theorems for every elliptic curve over ℚ

Session 615217b5, 2026-12-24 to 2026-12-26. Branch `feature/vvc-bigpicture`. Final head
`oracle/evidence/solve-strongbsd-20261221/LC67a_fullBSD_Q.lean` (10,087 lines, commit `9b7ac6af85`).
Every theorem named below was accepted by the Lean 4 kernel on Vast box 67380529 against the private build tree, and
every one that has an axiom print depends on `[propext, Classical.choice, Quot.sound]` only.

## The win in one paragraph

The target was the rank-0 lattice comparison: the step that ties the periods of a curve's newform to the curve's own
period lattice. It is proved in the kernel, for every elliptic curve over ℚ, in both signs. That took the whole
strong-BSD proof file from 7 kernel errors to 1, and the one error left is a single stated formula. On top of it the
session proved, as standalone theorems for every elliptic curve over ℚ: the modular parametrization; the sign of the
functional equation is (−1)^rank; the rank is read off the modular form alone; L(E,1) equals an explicit
fast-converging series; and the leading coefficient L^(r)(E,1) at every rank is an explicit integral of the modular
form. The analytic half of the Birch and Swinnerton-Dyer formula is now written with no L-function in it.

## Part 1. The whole proof: 7 kernel errors down to 1

| Step | Head file | Kernel errors | What closed |
|---|---|---|---|
| start | `LC22a_fullBSD_Q.lean` | 6 (from 7 at step 17) | base of the line |
| 21 | `LC27a_fullBSD_Q.lean` | 5 | **the rank-0 lattice block** |
| 26 | `LC32a_fullBSD_Q.lean` | 5 | the rank-1 imaginary part (Im L′(1) = 0) |
| 27 | `LC33h_fullBSD_Q.lean` | 2 | one formula stated once serves both theorems that needed it |
| 28 | `LC34a_fullBSD_Q.lean` | **1** | only the leading-term formula is left |
| ride | `LC67a_fullBSD_Q.lean` | 1 | 24 volleys of new theorems, the one goal unchanged |

How the lattice block was proved (step 21). The OAI library already held a rational comparison of period vectors
(`Twists.ratio`) and a calibration of a curve's cohomology frame (`ellipticCohomologyCalibration`). For 18 steps the
session treated the wall as having no library support; a census of the library refuted that, and the proof is:

- `LC/LCLib_ratio.lean`, theorem `FullBSDQ.LCLib.symbol_plus_rat`: every modular symbol's plus part is a rational
  multiple of the curve's own plus period.
- `LC/LCLib_cal.lean`, theorem `...MixedTate.Twists.LC_curve_calibrated_all`: every adapted frame of a curve over ℚ
  has its period values in the rational span of the lattice with the curve's g₂, g₃.
- About sixty `LC_*` lemmas in the head (`LC_torus_ode`, `LC_torus_rational`, `LC_tail_half_period`,
  `LC_real_periods_cyclic`, `LC_ratio_of_lattice`, ...) identify the real period integral of the BSD statement with
  the generator of the lattice's real points.

The library's twist chain was not compiled on the box (19,771 of 235,179 source files were). The session built a
private tree, `/root/lc_build`: 408 modules compiled privately behind 257,023 links into the shared build.

## Part 2. After the combo: the denominator of L(E,1)/period, the regulator, cusp symbols

| Theorem (in the head) | Statement in plain words |
|---|---|
| `FullBSDQ.S5Period.LC_symbol_mul` | the modular symbol is additive on Γ0(N) loops |
| `FullBSDQ.S5Period.LC_symbol_common_den` | one common denominator for all loop symbols |
| `FullBSDQ.LC_period_statement` | **for every curve: every Γ0(N) loop symbol has real part in ℚ·period** (the main proof's own term, lifted verbatim; the main proof now calls it) |
| `FullBSDQ.LC_rank0_value_den_all` | Re L(1) = t·period, and den(t) divides D·(a_p − (p+1)) for every prime p ≡ 1 mod N |
| `FullBSDTower.LC_torsion_of_canonicalHeight_zero` | canonical height zero ⇒ torsion |
| `FullBSDTower.LC_regulator_of_height_scaling` | for a homomorphism scaling heights by d between curves of rank r: d^r·Reg(E) = n²·Reg(E′) |
| `FullBSDQ.LCcuspSym`, `LCcuspSym_add_int`, `LCmazurTate` | cusp symbols, depending only on the cusp mod 1; the Mazur–Tate element |

## Part 3. The ride: 24 volleys, each one a new theorem for every elliptic curve over ℚ

18 of the 24 were accepted on the first fire. Notation: f the curve's newform, N its level, r the rank,
M_j = ∫_{x>0} (log x)^j · f(i x/√N) dx.

| # | Theorem | Statement |
|---|---|---|
| 1–2 | `LC_symbol_real_generator`, `LC_rank0_value_den_sharp` | the real parts of all loop symbols are integer multiples of one attained number ω = c·period; Re L(1) = s·ω and den(s) divides a_p − (p+1) for every prime p ≡ 1 mod N |
| 3 | `LC_root_number_parity`, `LC_parity_of_rank` | **the sign of the functional equation is (−1)^rank** |
| 4 | `LCCusp.cuspSym_is_symbol`, `LC_mazurTate_integral` | every cusp symbol is a modular symbol; every Mazur–Tate coefficient is integral after multiplying by a_p − (p+1) |
| 5 | `LC_infinite_order_point_of_root_number_neg` | sign −1 ⇒ a rational point of infinite order exists |
| 6 | `LC_regulator_scaling_mul_int` | the regulator theorem checked on multiplication by m |
| 7 | `LCLib.symbol_minus_rat`, `LC_modular_lattice_commensurable` | **the lattice comparison in both signs: one integer D with D·symbol(γ) in the curve's period lattice for every Γ0(N) loop** |
| 8 | `LC_modular_parametrization` | **X = ℘(D·F), Y = ℘′(D·F) are Γ0(N)-invariant and satisfy Y² = 4X³ − g₂X − g₃ with the curve's rational g₂, g₃** (F the Eichler integral) |
| 9 | `LC_modular_parametrization_differential` | dX/Y pulls back to D·2πi·f(z)dz |
| 10 | `LC_L1_in_lattice` | D·(a_p − (p+1))·L(E,1) is a period of the curve, with the same D |
| 11 | `LC_L1_real_period` | period = u·k·a_R with k ∈ {1, 2}; 2·D·(a_p − (p+1))·Re L(E,1) ∈ ℤ·a_R |
| 12 | `LC_manin_drinfeld` | every cusp maps to a torsion point of ℂ/L, of order dividing a_p − (p+1) |
| 13 | `LC_rank_zero_iff_symbol_ne_zero`, `LC_curve_lattice_unique` | rank 0 ⇔ the modular symbol from 0 to ∞ is nonzero; the curve's lattice is unique |
| 14 | `LCFricke.symbol_S_eq_series`, `LC_L1_series` | L(E,1) = (1 + w)·Σ (a_d/d)·e^(−2πd/√N), w the Fricke sign |
| 15 | `LCRoot.LC_L1_series_rank` | **f\|W_N = −(−1)^r·f and L(E,1) = (1 + (−1)^r)·Σ (a_d/d)·e^(−2πd/√N)** |
| 16 | `LCRoot.LC_L_deriv_integral` | if L(E,1) = 0: √N/(2π)·L′(E,1) = M_1 |
| 17 | `LCMellin.Tame.iteratedDeriv_mellin_one`, `LCRoot.LC_L_leading_integral` | **at every rank: √N/(2π)·L^(r)(E,1) = M_r** |
| 18 | `LCRoot.LC_sha_formula_iff_modular` | the open goal restated with (2π/√N)·Re M_r in place of Re L^(r)(E,1) |
| 19 | `LCRoot.LC_rank_eq_first_moment` | **n = rank ⇔ M_j = 0 for all j < n and M_n ≠ 0** |
| 20 | `LCRoot.LC_wrong_parity_moments_vanish` | M_j = 0 whenever j + r is odd |
| 21 | `LCLevel.f_axis_zero_of_two_levels`, `LCRoot.atlas_level_eq`, `LC_fricke_sign_and_series` | a newform is a Fricke eigenfunction at one level only; the library's level equals f.level; f.w = (−1)^r |
| 22 | `LCRoot.LC_fricke_sign`, `LC_rank_ge_two`, `LC_rank_odd` | for any newform of the curve: sign +1 and vanishing symbol ⇒ rank ≥ 2 |
| 23 | `LCRoot.LC_moments_at_level` | volleys 17 and 19 for one newform at its own level |
| 24 | `LCRoot.LC_axis_inversion`, `LC_rank_ge_three` | f(i/(Ny)) = (−1)^r·N·y²·f(iy); sign −1 and M_1 = 0 ⇒ rank ≥ 3 |

Standalone lemma files, each kernel-clean alone with its own axiom print: `LC/LCDen1.lean`, `LC/LCDen2.lean`,
`LC/LCPar1.lean`, `LC/LCCusp1.lean`, `LC/LCLat1.lean`, `LC/LCLib_minus.lean`, `LC/LCFricke1.lean`,
`LC/LCMellin1.lean`, `LC/LCMom1.lean`, `LC/LCLevel1.lean`.

## The numbers, with their receipts

| Number | Receipt |
|---|---|
| kernel errors 7 → 6 → 5 → 2 → 1 | `logs/LC22a_fullBSD_Q.log`, `LC27a`, `LC33h`, `LC34a`, `LC67a` (each ends with an `EXIT` line) |
| 1 error at `LC67a_fullBSD_Q.lean:5761:222` | `logs/LC67a_fullBSD_Q.log` line 1255 |
| 173 whole-proof files, 225 kernel logs of the LC line | `LC*_fullBSD_Q.lean`, `logs/LC*.log` |
| 124 logs on the box, 124 at home | `LC/box_probe_logs.txt` |
| 24 volleys, 18 first-fire | ledger keys `wilder/strongbsd-cowboy-*` |
| 131 `LC_*` theorems in the final head | `grep -c "^theorem LC" LC67a_fullBSD_Q.lean` |
| whole-proof fire about 170–190 s, lemma file about 40 s | the `wall=` field of every fire line in `LC/fire_*.log` |
| private tree: 2,819 real files, 370 MB, 257,023 links | `LC/b2/MANIFEST.json`, `lc_build_links-20261226.txt.gz` |

## What is still open: the kernel's own goal

One goal, in theorem `LC_leading_term_formula` of the head, exactly as the kernel prints it:

```
⊢ ↑(Nat.card ↥E.tateShafarevich) =
    (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re * ↑(Nat.card ↥(AddCommGroup.torsion E.Point)) ^ 2 /
      (↑(Module.finrank ℤ E.Point).factorial * (period E * Affine.Point.regulator E) *
        ↑(toProjective E).tamagawaProduct)
```

In words: |Sha| = Re L^(r)(E,1)·|torsion|² / (r!·period·regulator·Tamagawa product). By volley 18 the same goal reads
|Sha| = (2π/√N)·Re M_r·|torsion|² / (r!·period·regulator·Tamagawa product). `fullBSD_Q` carries `sorryAx` from this
goal alone. Constants not yet computed: the integer D of the parametrization (it exists and is nonzero), and the
rational c in ω = c·period.

## Ledger

- /solve combo: `solve/strongbsd-lc1b-...` through `solve/strongbsd-lc45-period-statement-standalone-denominator-unconditional`
  (44 keys), winner row `winner/strongbsd-solve-615217b5-20261225`, door card `solve/rank0-lattice-proved`.
- Tools: `ops/solve-lc-shot-fire-and-seven-to-six`, `ops/solve-lc-cast-lint-and-eight-wide-private-fire`,
  `ops/solve-lc-probe-loop`, `ops/solve-lc-bundle-hole-walls-tools`, `ops/solve-lc-warm-kernel-on-the-private-tree`,
  `ops/solve-lc-saved-in-git-e6258491c5`.
- Ride: 25 keys `wilder/strongbsd-cowboy-*`, closing row `wilder/strongbsd-cowboy-ride-closed-24-volleys`.

List them: `python oracle/tools/vvc_ledger.py keys | grep -E "strongbsd-lc|strongbsd-cowboy|solve-lc"`

## Where everything lives

Repo (all under `oracle/evidence/solve-strongbsd-20261221/`):

- Heads: `LC*_fullBSD_Q.lean` (173 files). In git: LC22a, LC27a, LC33h, LC34a, LC35e, LC37a, LC38a, LC39a, LC40a,
  LC41c, LC42a, LC43a, LC44a, LC45b, LC45c, LC46a, LC47c, LC48c, LC49a, LC50a, LC53a, LC55a, LC56a, LC57b, LC58a,
  LC59b, LC60a, LC62a, LC63a, LC64a, LC66a, LC67a. Every other head is rebuilt from its spec.
- Builders and specs: `LC/mk_spec26.py` … `LC/mk_spec67.py`, `LC/spec_LC*.json`, `LC/mk_cal.py`, `LC/mk_minus.py`.
- Tools: `LC/lc_shot.py` (build a head from a spec), `LC/lc_fire.sh` (fire up to 8 heads), `LC/lc_priv.sh` (fire a
  lemma file), `LC/box_private_build.py` (build the private tree), `LC/lc_walls.py`, `LC/b2_put_verify.py`.
- Kernel logs: `logs/LC*.log`.
- The brief to Gemini and its use: `LC/GEMINI-BRIEF-sha-formula.md`.
- Commits, oldest to newest: `e6258491c5`, `e65c3bc480`, `98d36f6abf`, `9ec5a06b36`, `e62273ee03`, `bf04438fa7`,
  `f2e79dae9b`, `4e85d0bc12`, `f4dfd20be5`, `74cf34819d`, `018f9fc6af`, `173f674b1f`, `70f98bab1c`, `239341dfe1`,
  `7be563fa2b`, `821e40b9cf`, `e0bd494a45`, `55667923fb`, `9b7ac6af85`.

Backblaze B2, bucket `oracle-data-corpus`, prefix `strongbsd/615217b5-lattice-comparison/20261226/`:

| Object | Bytes | sha256 | What it holds |
|---|---|---|---|
| `lc-line-local-20261226.tgz` | 26,594,258 | `635746124c708572d242044e305bab47e0d585af75293c5b7cec38c088611a58` | 1,211 files: every `LC*_fullBSD_Q.lean` head, every `logs/LC*.log`, the whole `LC/` folder |
| `lc_build_real-20261226.tgz` | 107,946,028 | `5cdc068aa05b41a6f62e6bfb76e3d25b5836165d202596f708756bcfba3c0c1f` | the private build tree's 2,819 real files from the box (`/root/lc_build`) |
| `lc_build_links-20261226.txt.gz` | 1,672,660 | `7a7bd8bf87fa4ff2ffad1a9291582bc3c6425d5a001eb66b1c6b91489856c49f` | the tree's 257,023 links into the shared build |
| `MANIFEST.json` | 618 | `a0b9ca48b21d07bf4828d9c9cb6df3853ea7a82c6747ac350f17421a8af79df6` | names, sizes and checksums of the three above |

Each object was uploaded, then read back from B2 and its sha256 compared: 4 of 4 verified, 0 deleted. The two box
files also match the checksums taken on the box before the copy. Receipt: `LC/b2/B2-RECEIPT.json`; upload log
`LC/b2/put.log`. Local copies stay in `LC/b2/`.

## One command per headline

All from `oracle/evidence/solve-strongbsd-20261221/`, on a Lean box holding the shared OAI build at `/root/oai/lean`
and the private tree at `/root/lc_build` (restore `lc_build_real-20261226.tgz` at `/`, recreate the links from
`lc_build_links-20261226.txt.gz`, or rebuild with `LC/box_private_build.py`).

| Headline | Command |
|---|---|
| the whole proof at one error, with every theorem of Parts 1–3 and their axiom prints | `bash LC/lc_fire.sh --priv LC67a_fullBSD_Q.lean` |
| the rank-0 lattice block (5 errors, none in the block) | `bash LC/lc_fire.sh --priv LC27a_fullBSD_Q.lean` |
| the calibration theorem alone | `bash LC/lc_priv.sh LC/LCLib_cal.lean` |
| the minus-period comparison alone | `bash LC/lc_priv.sh LC/LCLib_minus.lean` |
| sign of a functional equation = (−1)^order (Mathlib only) | `bash LC/lc_priv.sh LC/LCPar1.lean` |
| every derivative of a Mellin transform (Mathlib only) | `bash LC/lc_priv.sh LC/LCMellin1.lean` |
| every cusp symbol is a modular symbol | `bash LC/lc_priv.sh LC/LCCusp1.lean` |
| L-value at the Fricke point and its series | `bash LC/lc_priv.sh LC/LCFricke1.lean` |
| one Fricke level only | `bash LC/lc_priv.sh LC/LCLevel1.lean` |
| rebuild any head from its base | `python -u LC/lc_shot.py <BASE> <OUT> LC/spec_<OUT>.json` |
| re-verify the Backblaze copies | `python -u LC/b2_put_verify.py put` |
