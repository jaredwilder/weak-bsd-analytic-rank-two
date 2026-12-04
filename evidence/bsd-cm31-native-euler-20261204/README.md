# Native CM31 inert Euler factor: kernel receipt

For every rational prime p congruent to 11 modulo 372, the actual native
number-field local polynomial of E2605 over Q(sqrt(-31)), at the constructed
inert prime, is (1 + p X)^2 in Z[X].

## Proof chain
- PureGauss: sum over coordinate slices to evaluate pure Gauss sums and
  Jacobi sums of nontrivial characters trivial on the base field.
- Quartic: cyclic finite-field units give fourth powers of all nonzero
  base-field elements when 4 divides q+1, and a quartic character.
- CubicCount: exact square-fiber reindexing into two Jacobi sums.
- Supersingular: actual elliptic point cardinality (q+1)^2 for the
  indicated quadratic finite field and nonzero base parameter, using
  the existing CslibFrontier character-sum point-count theorem.
- CountJoinSafe: renamed copy of Claude's CountJoin.lean to avoid duplicate
  declaration collisions with E13Base. This is reused mathematics, not
  a newly discovered minimal-model theorem.
- CM31Count: specialize to the actual quadratic residue model at all
  primes in the progression.
- NativeLocal: transport the count through the prior completed residue
  field equivalence, unit-discriminant good reduction, and the arbitrary
  chosen minimal-model theorem. Substitute q=p^2 and trace=-2p into the
  actual native local polynomial.

## Scope
This proves the local denominator on one infinite progression, not the
global quadratic base-change L-function identity. Other inert, split,
ramified and bad places remain to be addressed. The Gross-Zagier identity,
Heegner trace construction and global Kolyvagin descent remain open.
Neither E2605 weak BSD nor unrestricted weak BSD is closed by this work.
The finite-field identities are classical; no world-priority claim is made.
The K31 field here differs from the K71 pair-detection lane of PR13.
Replay uses existing compiled peer dependencies, not a clean rebuild
of the full transitive dependency estate.

Six new proof modules and one compatibility-renamed Claude module.
