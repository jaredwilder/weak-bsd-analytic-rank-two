# SOLVE7: the rank-0 period comparison for strong BSD over ℚ, kernel-checked

Session 51cd1dee, 2026-12-24 to 12-25 (`/solve use the frontier formalizer to close the final BSD gaps, period`).
Whole-proof file: `oracle/evidence/solve-strongbsd-20261221/SOLVE7_36_fullBSD_Q.lean` (770 KB, 7,700+ lines).
Its frozen last theorem is `theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E` (statement sha bba90fc249f71e7c), never weakened.
Newest kernel log: `logs/SOLVE7_36_fullBSD_Q.log` (EXIT 1, 3 errors).

## The win in one paragraph

For **every** elliptic curve C over ℚ and its modular newform f, the real part of the newform's period at the S-symbol is a **rational multiple of the curve's real period**: Re{S}_f = c·Ω_C with c ∈ ℚ. That is the rank-0 rationality step of strong BSD, L(E,1)/Ω ∈ ℚ. It is now proved inside the whole-proof file with no sorry, admit or axiom. It splits into two halves, and both are closed:

- **The curve half (built here from nothing):** u·Ω_C is a point of the curve's complex lattice, where u is the scale of the isomorphism from C to the standard torus ℂ/(ℤτ+ℤ). The proof follows the real locus of the curve through the Weierstrass ℘-function. With one real root, Ω = u·2t₀. With three real roots, it proves that the bounded oval is exactly the image of one sweep of the torus, so Ω = u·4t₀.
- **The form half:** u·a′·Re{S}_f lies in the same lattice for some nonzero integer a′. It closes through the library's plus-period comparison (`symbol_plus_rat`, built on the OAI Kuga/Deep comparison), calibrated against the curve lattice.

Together they give Re{S}_f/Ω_C ∈ ℚ (`S_symbol_rational`), which closes the rank-0 rationality obligation.

## Kernel-checked results (all in SOLVE7_36_fullBSD_Q.lean)

### Curve half: the real period is a lattice point

| Theorem | What it says |
|---|---|
| `LC_curve_real_period` | the curve lattice contains a nonzero real point u·r |
| `LC_curve_imag_period`, `LC_first_imag_period` | it contains a nonzero purely imaginary point u·(iy), and there is a smallest such y₀ |
| `LC_curve_lattice_conj` | the curve lattice is closed under complex conjugation (g₂, g₃ rational) |
| `LC_lattice_re_double` | u·2Re(z/u) ∈ L for every lattice point z |
| `LC_real_lattice_points` | every real lattice point is k·2t₀ (u·r ∈ L ⇒ r ∈ 2t₀ℤ) |
| `LC_imag_lattice_points` | every imaginary lattice point is k·y₀ |
| `LC_first_turning`, `LC_turning_value_root`, `LC_ray_positive` | the first turning point t₀ of the real branch, where it meets the largest root e₁ |
| `LC_real_branch_ge` | x(t₀) ≤ x(a) for every real a off the lattice (e₁ is the minimum of the real branch) |
| `LC_shifted_branch_real`, `_deriv`, `_ode`, `_deriv_ne` | the shifted branch t ↦ ℘(u(t+iy₀/2)) is real and injective, and solves the ODE |
| `LC_image_substitution` | ∫ over the swept oval of (√Ψ)⁻¹ = t₀ (substitution through the branch) |
| `LC_real_value_reflect`, `LC_real_value_lines` | a real ℘-value forces z ∓ u·conj(z/u) ∈ L, so z lies on one of four line families |
| `LC_vertical_branch_real`, `LC_vertical_deriv_re_zero`, `LC_vertical_psi_nonpos` | on the vertical lines, Ψ ≤ 0, so the oval meets none of them |
| `hcover`, `hbelow`, `hsetEq` (in the three-root branch) | the oval {Ψ > 0, x ≤ e₁} is exactly the sweep, which stays below e₁ (by the intermediate value theorem) |

Closing lines: `rw [hsetEq, hoval']` and then `⟨2m, 2n, linear_combination 2·hmn⟩`. So u·Ω_C ∈ L in both the one-root and three-root cases.

### Form half: the newform's periods

| Theorem | What it says |
|---|---|
| `S_ratio_to_gamma0` | Re{S}_f = k·Re{γ₁}_f for a Γ₀(N) loop γ₁ with Re{γ₁}_f ≠ 0, k ∈ ℚ |
| `re_ratio_rat`, `im_ratio_rat` | real (imaginary) parts of Γ₀ periods are rational multiples of any nonzero one (Galois descent) |
| `LC_prop_of_generators` | generic closure induction (avoids a whnf timeout the inline version hit at 1.6M heartbeats) |
| `hadd1`, `hadd0`, `hgmul`, `hginv`, `hfg` | γ ↦ {γ}_f is additive on Γ₁(N) and Γ₀(N); the good set is a subgroup; Γ₀(N) is finitely generated (Schreier from SL₂(ℤ) = ⟨S, T⟩) |
| **ported from OM216a:** `LC_curve_pair`, `LC_lattice_conj_of_real`, `LC_real_period_exists`, `LC_real_periods_cyclic`, the `LCLibImport` section (`symbol_plus_rat`, `LC_curve_calibrated`, `cal_of_lattice`, `re_rat_of_two_multiples`) | {S}_f + conj = R·(v_j + conj v_j) for an adapted period frame of C; d·v_j lies in the curve lattice M_c; the real points of M_c are ℤ·a_R; so Re{S}_f = q·a_R |
| `LatticeScale (stdPair τ) M_c u⁻¹` | translates M_c membership into membership in the lattice of τ: u·den(q)·Re{S}_f ∈ lat τ |

The generator, real/imaginary and anchor chain (the `hparts`/`hanc` blocks) was a real kernel-accepted route. It became unnecessary once the S-anchor closed directly; its 14 KB text is saved at scratchpad `form_half_generator_route_fire86.lean.txt` (copied into the B2 archive below).

## The fires (each one a whole-proof file at the kernel)

| Fire | Verdict |
|---|---|
| fire83/84 | real parts reduce to one anchor (re_ratio_rat): 4 errors, accepted |
| fire85 | imaginary parts reduce to one anchor (im_ratio_rat): 4 errors, accepted |
| fire86 | real anchor moved to the S-symbol: 4 errors, accepted |
| fire87 | form half closes from one S-anchor scale, imaginary route removed: 4 errors, accepted |
| ff90/ff91 (Frontier Formalizer, `offense_fire.py --script graph/om_priv.sh`, private tree /root/lc_build) | **REDUCED: 4 → 3 errors; the form half is closed** |

Regenerate the headline fire: `python oracle/frontier_formalizer/offense_fire.py fire --root oracle/evidence/solve-strongbsd-20261221 --shot <copy of SOLVE7_36_fullBSD_Q.lean under a new stem> --base OM216a_fullBSD_Q --script graph/om_priv.sh --timeout 900`

## What is still open (the kernel's own goals)

1. `SOLVE7_36_fullBSD_Q.lean:6897:64` (`Q2a_rank0_padic_bad`): `padicValRat p c = padicValRat p (q * u)` at the finitely many primes dividing c or q·u, where c = L(E,1)/Ω′ and q = #Sha·∏c_p/#tors². The other primes hold trivially, so this is the rank-0 BSD formula itself.
2. `6960:6` and `6961:6`: the rank ≥ 1 branches of the leading-coefficient formula, `(iteratedDeriv r L 1).re / r! = q·Ω·Reg` (r ≥ 2) and `(deriv L 1).re = q·Ω·Reg` (r = 1).

Each needs a theorem relating #Sha to L-values over ℚ. The libraries on the box have none: OAI's Sha files prove finiteness, and its Kato–Trihan file is BSD over function fields. The other session's `bsd-ell-part-good-primes` campaign attacks the ℓ-parts of goal 1.

## Ledger

81 keys under `solve/strongbsd-solve7-*` (`python oracle/tools/vvc_ledger.py keys | grep strongbsd-solve7`). The headline rows are `curve-half-closed`, `form-half-closed`, `form-half-one-anchor`, `real-anchor-at-S`, `form-hole-two-anchors`, `one-root-case-closed`, `oval-covering-all` and `wind-down`.

## Where everything lives

- Repo: `oracle/evidence/solve-strongbsd-20261221/SOLVE7_36_fullBSD_Q.lean` and `logs/SOLVE7_36_fullBSD_Q.log`. Nothing is committed (the `git add -A` ban applies; commit through /devops with explicit paths).
- B2: `archives/strongbsd/51cd1dee-solve7.tar.gz` (the file, its log, this doc, and the scratchpad backups: the pre-port file, the generator route, and the import-failure log). Its sha256 is printed by `b2_stream_archive.py` at upload.
