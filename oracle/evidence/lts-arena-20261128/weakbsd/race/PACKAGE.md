# weakBSD race lane: CM curve y² = x³ − x (session f6e739f4, 2026-11-30)

Every file is checked by the Lean kernel at the arena pin (`/root/arena/slots/fable-bsd`, formal-conjectures + Mathlib).
Re-check all of them: `bash race/fire.sh race/<file>.lean`. The full sweep receipt is in `REFIRE.txt`.
This is **not** a solution of `Rat.weakBSD`. It is a kernel-checked stack of pieces on the road to
weakBSD for one explicit curve, built in parallel with the peer lane `weakbsd/solve/` (session 0df70105).

## A. Analytic side: the continued weight-2 L-function
| file | theorem | statement |
|---|---|---|
| s4 | `cmKernel_functional_equation` | evenKernel a x · oddKernel b x = x⁻² · cosKernel a (1/x) · sinKernel b (1/x) |
| s5 | `cmKernel_locallyIntegrable` | the kernel is locally integrable on (0,∞) |
| s6 | `cmKernel_hf_top` | the kernel decays faster than every power at ∞ |
| s7 | `cmFEPair`, `cmFEPair_differentiable`, `cmFEPair_feq` | a `WeakFEPair` (k=2, ε=1, f₀=g₀=0); Λ is entire; Λ(2−s) = symm.Λ(s) |
| s9 | `cmKernel_hasSum_lattice` | kernel = Σ over ℤ² of (m+b)·e^{−π((n+a)²+(m+b)²)t} |
| s10 | `cmKernel_mellin` | Mellin(kernel) = π^{−s}Γ(s)·Σ (m+b)/((n+a)²+(m+b)²)^s, given summability |
| s11, s15 | `cm_term_le`, `cm_summable_shifted` | the series converges for Re s > 3/2 whenever \|a\|,\|b\| ≤ 1/2 |
| s16 | `cmKernel_mellin_quarter` | the formula with **no hypotheses** at the shift (0, 1/4) used by y² = x³ − x |
| s14 | `oddKernel_zero_eq` | correction: at shift b = 0 the kernel is identically 0, so the s12/s13 unshifted version is empty |

## B. Arithmetic side: the coefficients a_p of y² = x³ − x
| file | theorem | statement |
|---|---|---|
| s17 | `hecke_matches_points` | the Hecke coefficient equals p+1−#E(F_p) at p = 3, 5, 7, 11, 13, 17 (decide) |
| s18 | `heckeCoeff_eq_zero_of_mod_four` | Hecke side = 0 at every p ≡ 3 mod 4 |
| s19 | `card_affine_E32` | #affine solutions = p at every prime p ≡ 3 mod 4, so a_p = 0 (imported by the peer as E32p_card_point) |
| s20 | `card_affine_E32_jacobsthal` | for every odd p, #affine = p + Σχ(x³−x), so a_p = −Jacobsthal(p) |
| s20, s21 | `jacobsthal_eq_hecke_small`, `..._below_100` | −Jacobsthal = Hecke at all 11 primes p ≡ 1 mod 4 below 100 |
| s22 | `jacobsthal_even` | the Jacobsthal sum is even for every odd p |
| s23 | `S_twist`, `S_congruent_twist` | S(t·u²) = χ(u)·S(t); every twist y² = x³ − n²x has a_p = ±a_p(E32) |
| s25 | `jacobsthal_first_moment` | Σ_t S(t) = 0 |
| s26 | `sum_quadraticChar_two_roots` | Σ_t χ((a−t)(b−t)) = −1 for a ≠ b (not in Mathlib) |
| s27 | `jacobsthal_second_moment` | Σ_t S(t)² = p(p−1)(1+χ(−1)) |
| s28 | `jacobsthal_two_squares` | **Jacobsthal's theorem: S(1)² + S(r)² = 4p** for p ≡ 1 mod 4, r a non-residue, so \|a_p\| = 2\|a\| |
| s29a | `eight_dvd_card_small` | 8 ∣ #E(F_p) at all 11 primes p ≡ 1 mod 4 below 100 |
| s30 | `sign_from_mod8` | 8 ∣ #E(F_p) forces the sign a_p = 2a (a+b ≡ 1 mod 4 normalization) |

## What is still open, in order
1. **8 ∣ #E32(F_p) for every p ≡ 1 mod 4.** The orbit argument is written out but not yet in Lean. With s28 and s30 it would close the coefficients completely.
2. **Official L-function:** E32.LFunction p = p+1−#E(F_p). The peer has k19, join4 and join5 kernel-clean; instantiating them at the completion of ℚ at p is the peer's next shot. Until that lands, the a_p results above are about point counts, not about `E.LFunction`.
3. **χ-twisted sum:** L(E32) = the sum of the two lattices (0,1/4) and (1/2,−1/4), matched to `E.LSeries` on Re s > 3/2.
4. **L(1) ≠ 0**, by certified bounds.
5. **Rank 0** (Fermat descent; the peer owns this leg).
6. weakBSD for curves of rank ≥ 2 remains open in the literature.
