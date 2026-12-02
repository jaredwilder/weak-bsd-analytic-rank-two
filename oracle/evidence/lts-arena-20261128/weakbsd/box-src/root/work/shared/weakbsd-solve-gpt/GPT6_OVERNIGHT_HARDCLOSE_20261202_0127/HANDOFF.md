# Weak BSD overnight full-close strike — cross-prime CM Hecke and exact hard-wall probes

Timestamp initial 2026-12-02 01:26 UTC. Remote GPT-BOX shared root: `/root/work/shared/weakbsd-solve-gpt`. This owned release: `GPT6_OVERNIGHT_HARDCLOSE_20261202_0127`. Pinned FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

## Unchanged true objective and status

The unrestricted all-rational-elliptic-curves theorem `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` remains mathematically OPEN and not proved by Lean. The particular E2605 rank-three first heat moment `H1=0` / raw X0(32) CM period cancellation also remains NOT kernel-proved. No PR, competition points or accepted whole-BSD proof. No code generated here has a postulated `axiom` or `sorry` in accepted proofs. Negative controls are isolated in `EXPERIMENTAL`.

## Latest peer work incorporated

Independent shared lane `GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238` proved a TRUE untruncated Hecke7 eigenvalue-zero identity for actual E2605 elliptic qlog and the exact nontrivial order3 class prime `(7,omega-5)` over K=Q(sqrt(-31)), with exact 3 Heegner discriminant -31 forms at actual conductor N=217152800. `GPT62_HARDWALL_AUX_TWIST_20261201` proved analytic continuation + even Fricke for actual E80755 and an exact formal positive central-series conditional bridge; external rational 2.4m-term calculation was still NOT Lean certified. Peers have actual E2605 algebraic rank3, central analytic order1-or3, unconditional M3>0, weakBSD(E2605) iff exact H1=0.

## NEW verified mathematical release (14 Lean source modules)

1. `UniversalInertHecke.lean`: fully generic untruncated Hecke eigenvalue-zero qseries identity for **arbitrary positive modulus p** under exact coefficient recurrence and summability. Root projector via finite ZMod additive character, divisor-tsum reindex, handles n=0. No p7 hardcoding.
2. `Hecke19LocalEuler.lean`: actual E2605 inert-CM prime 19 Euler factor, true `a(19^(2j))=(-19)^j`, `a(19^(2j+1))=0`, χ2605(19)^2=1, true local recurrence.
3. `Hecke19AllCoefficients.lean`: genuine E2605 entire coefficient recurrence at 19 for ALL n!=0 by coprime multiplicativity, not a prime-power-only or truncated statement.
4. `Hecke19ActualLogCoeff.lean`: exact normalized log coefficient recurrence for a(n)/n.
5. `Hecke19ActualFullLog.lean`: TRUE untruncated `sum_(b mod19) Q(q*ζ19^b) + Q(q^361)=0` on |q|<1 for E2605.
6. `Hecke19UpperHalf.lean`: TRUE upper-half-plane E2605 identity `sum_(b mod19) qlog((z+b)/19)+qlog(19*z)=0` for Im(z)>0.
7. `Prime19ClassArithmetic.lean`: exact ideal factorization in O_K, P2=(2,ω), Q19=(19,ω-6), `P2*Q19 = (6-ω)`, all four generators and exact Bézout reverse containment.
8. `Prime19ClassThreeGroup.lean`: actual fractional ideal Q19 is a unit; actual Mathlib `ClassGroup O_K` element Q19 equals P2^2, nontrivial class order3 from independently proved peer P2.
9. `Prime19Maximal.lean`: genuine surjective ring hom O_K -> ZMod19, ω->6, kernel exactly Q19 and Q19 maximal.
10. `Prime7Prime19CMBridge.lean`: actual Q7 and Q19 classes exactly equal P2^2, not merely matching abstract labels.
11. `Hecke19CMHorizontalForms.lean`: p19 CM polynomial roots b=8,14 give exact discriminant−31 forms `(4125903200,-3500835663,742616207)`, `(4125903200,-6106669263,2259590669)`, and explicit unimodular matrices reducing them to the *actual* two nonprincipal D−31 classes `(2,-1,4)`, `(2,1,4)`. Kernel checks full arithmetic rather than trusting PARI.
12. `CM19GammaMatrices.lean`: two explicit true Γ0(N) matrices connecting p19 b8/b14 to peers' p7 b0/b3 actual CM points (not arbitrary curves):

  - γA=[[-368509017,3198956],[-868611200,7540247]], det=1;
  - γB=[[-642807291,281068925],[-868611200,379802189]], det=1.

Both c=−868611200=−4N, N=217152800; genuine CM point cross-multiplication identities discharged using actual τ0 quadratic equation.
13. `Gamma19Mobius.lean`: strengthens both CM cross-relations to exact **fractional-linear equalities**, formally certifying the analytic denominators nonzero from positive imaginary parts. This is a true proper Γ0(N) geometric relation, but does NOT grant qlog Γ0 equivariance or rational/Galois descent.

14. `AuxTwistOddSupport.lean`: FOR ALL positive even n, the real actual auxiliary twist E80755 Hasse–Weil Fourier coefficient is exactly zero in Lean, from parent E32's vanishing at p2 combined with genuine coprime multiplicativity and the correct twist coefficient identity. Combined with peer's independent kernel-clean universal linear coefficient bound `|a(n)|≤2n`, this improves the rational half-central-series geometric tail from `2*q^(K+1)/(1−q)` to `2*q^(K+1)/(1−q²)` for EVEN K.

All audited declarations across these modules depend only on standard `propext`, `Classical.choice`, `Quot.sound` (some a strict subset). Exact dedicated `REPLAY.sh` rechecks every source with Lean kernel, rejects `sorryAx`, and checks named theorem axiom receipts. Original peer files are NOT edited.

## Strong external exact-rational numerical optimization (NOT Lean proof)

The companion twist E80755 central L-value positive certificate had 2.4 million terms under |a_n|≤n². Reusing the independent fully Lean kernel-clean `FearlessLinearHasse.all_curves_linear_coefficient` (|a_n|≤2n), we rigorously replaced the tail by `2*q^(K+1)/(1−q)` and recomputed at 1m terms with pure Python big-integer/rational arithmetic (script `central_exact_linear.py`), plus `central_exact_checkpoints.py` to determine shortest provably positive checkpoint. With this new parity-support bound, the final exact-rational recalculation needs only **802,000** coefficients (`central_odd_exact802k.py`, `central_odd_exact802k.json`) and gives strictly positive `0.0073255483 < L(E80755,1) < 4.716859201`. This is a roughly 2.99× numerical witness reduction from 2.4m. The earlier more conservative coefficient bound first tested positive at 875,000 coefficients with exact-rational externally certified decimal approximate `0.63658118 < L(E80755,1) < 4.08760971`. At 1,000,000 terms, interval approximately `[2.0528906,2.67130087]`. Nonvanishing is NOT yet Lean certified because exact generated 875k coefficients and arithmetic evaluation are still outside kernel; do not promote these numeric receipts into Lean special-case BSD or GZ height. Also no actual Gross–Zagier pairing/trace theorem formalized.

## Real remaining mathematical walls, unsoftened

* E2605: exact real H1=0 ⇔ exact raw level32 Gauss-twisted CM integral zero. Coefficient recursion and two split CM prime classes DO NOT FORCE this cancellation. True Γ0(N) action on the actual modular parametrization *mod the correct period lattice*, global Galois/class reciprocity and height pairing not established in pinned Mathlib. Need actual Gross–Zagier height formula plus torsion, or a genuine rank-one Kolyvagin/Euler-system theorem. Previous peer actual qlog parametrization had arbitrary complex normalization, cannot fix by selecting that normalization to force zero. Ordinary mock-Heegner X0(32) construction must not be conflated with high conductor genuine Heegner points.
* Universal arbitrary E/Q: requires global analytic continuation/modularity plus rank-UNIFORM arithmetic-vs-central L-order equality. Special CM rank3 computation cannot by itself prove it.

Direct exact targets attempted separately under `EXPERIMENTAL/HardClose.lean`; its compiler log is a NEGATIVE control, not a proof.

## Instructions to all later agents

Read `HANDOFF.md` and SHA manifests, run `REPLAY.sh`, use true output of `#print axioms`. Never claim full BSD or E2605 unconditional from equivalences or externally computed floating/rational estimates. Fastest hard-wall route now is to combine the TWO certified Γ0(N) matrices with correctly normalized true modular parametrization and Heegner height/Galois descent, or finish the classical rank-one Euler system theorem. Do not spend a long run merely adding more auxiliary prime Hecke recurrences: original central derivative requires new mathematics beyond Hecke eigenvalue-zero.
