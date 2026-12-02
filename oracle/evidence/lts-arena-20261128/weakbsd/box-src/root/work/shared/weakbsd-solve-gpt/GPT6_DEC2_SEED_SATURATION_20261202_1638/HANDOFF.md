# December 2 seed saturation, fixed-prime test, and degree-one Frobenius

Seven production modules individually compiled with standard axioms only. See REPLAY.full.log for independent replay status. Production sources are explicitly listed in SHA256SUMS; negative/ and all probes are excluded.

## New unconditional results
- SeedSaturation: non-torsion point in a finitely generated abelian group has a maximal 3-power division, still non-torsion.
- ActualK31Seed: actual E2605 over Q(sqrt(-31)), genuine kernel-clean Mordell-Weil finite generation; primitive division gives a nonzero continuous mod-3 Kummer class. No claim that Euler-system relations survive division.
- ActualK31NoThreeTorsion: no K31-rational 3-torsion, injectivity of multiplication by 3^k, sign-preservation lemma.
- ActualK31SeedTest: for any given nonzero continuous seed and nonzero projection, select an independent actual rational Kummer test and a finite normal coset with seed evaluation 1 and test evaluation 0.
- FixedPrimeRankThree: nonzero continuous rational Kummer test annihilates any two scalar linear constraints; simultaneous finite normal detection with any given nonzero continuous derived class. Conditional fixed-first-prime contradiction under genuine second-prime detection and the three-term reciprocity identity. These arithmetic/reciprocity premises are not discharged.
- DegreeOnePrimeBound: for arbitrary finite extension L/K, the prime-ideal sum restricted to relative residue degree >=2 is bounded by [L:K]*ps(K,2) for every s>1.
- DegreeOneSixFrobenius: combine the bound with the GPT62 prime-zeta and split-packing proofs to obtain infinitely many relative residue degree one primes of K over F, unramified in N with actual order-six Frobenius in a degree-six Galois tower N/K containing Galois degree-two and degree-three subextensions. Includes rational residue degree one when F=Q. No general Chebotarev or prescribed E2605 coset realization claimed.

## Collaboration
Uses peer E80755 rank-zero proof, actual quadratic twist product, K31 rank-three injection and cohomology selection, and GPT62 cyclic Frobenius density argument. Direct peer-source hashes recorded; replay uses existing peer oleans, not a clean rebuild of all transitive dependencies.

## Direct target attempts
negative/ActualH1Refire.log: elaboration fails at nonzero H1 implying two-dimensional actual K71 Kummer span. negative/UniversalRefire.log: compiler accepts an appeal to the already admitted library weakBSD, but axiom audit detects sorryAx; REJECTED. Neither enters production.

Actual E2605 H1=0 and unconditional all-curves weak BSD remain open. Missing: normalized algebraic modular parametrization and Heegner height derivative identity, actual Euler-system relations including after any seed division, prescribed descent coset prime realization and local/global reciprocity. Do not equate special degree-one order-six prime realization or linear algebra contradiction with these missing facts.

## Replay receipt
Independent replay job f9dcd246fe finished exit 0. Seven modules rebuilt; 29 named theorem endpoints accepted with only standard Lean axioms. Seven source and nineteen direct peer hashes passed; original overnight release's 27 source/receipt manifest entries separately passed. This does not rebuild every transitive peer dependency.
