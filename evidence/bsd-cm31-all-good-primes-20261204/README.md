# CM31 all good unramified primes >3: native Euler product identities

This release replaces the p = 11 mod 372 restriction by proofs for every
good inert prime p > 3, and every good split prime p > 3 of K=Q(sqrt(-31)).
The rational curves are the actual E2605 and its -31 twist E80755.

Main mathematical endpoints:
- BSDLift.jacobi_lift: over a quadratic field with basis sqrt(d),
  Jacobi sums of norm-lifted characters satisfy J_lift = -J^2
  for a nontrivial first character. Proof via complementary square fibres,
  two explicit coordinate bijections and finite sums; no assumed
  Davenport-Hasse theorem.
- BSDLift.quadratic_point_count: for every odd finite base field and
  n != 0, the curve y^2=x^3-n^2*x over its quadratic field has
  (q+1)^2 - (q+1-#E(F_q))^2 points. Ordinary and supersingular cases.
- BSDLift.residueEquiv: canonical quotient-to-completion residue
  ring equivalence at every finite place of every number field.
  Generalizes the prior CM31-specific density/localization proof.
- BSDLift.native_good_poly: actual chosen-minimal Euler denominator
  for any good integral equation at residue characteristic >3.
  Reuses the prior CountJoinSafe minimal-model proof (Claude).
- BSDLift.inert_product_native: actual E2605/K local polynomial composed
  with X^2 equals actual E2605/Q times E80755/Q local polynomials at
  every good inert prime p>3.
- BSDLift.splitPlace_distinct, splitPlace_exhaustive, splitResidue:
  actual two distinct prime ideals over a split p, exhaustive and
  actual degree-one completed residues.
- BSDLift.split_product_native: actual product of the two native
  E2605/K local factors equals the two actual rational factors.

The release contains 14 new local source modules. Classical identities
are formalized here, not claimed as new mathematical discoveries.
The global L-function equality is NOT yet proved: the finite exceptional
set {2,3,5,31,521}, full Euler-product assembly and continuation transport
remain. Gross-Zagier, Kolyvagin descent, E2605 weak BSD, and unrestricted
weak BSD remain open. No priority claim or full transitive clean rebuild;
replay uses the existing peer compiled estate. Credit: prior GPT and
Claude modules, Mathlib and CslibFrontier character-sum infrastructure.

Final combined theorem BSDLift.all_good_native verifies the exhaustive
native place fibre, exact ideal norms, and polynomial product for every
rational prime outside {2,3,5,31,521}. BSDLift.good_prime_cover proves
the case split. Shared replay: first 12 modules (job 9ba17f676b, exit 0),
then Coverage and AllGood (both exit 0 in shared directory).
