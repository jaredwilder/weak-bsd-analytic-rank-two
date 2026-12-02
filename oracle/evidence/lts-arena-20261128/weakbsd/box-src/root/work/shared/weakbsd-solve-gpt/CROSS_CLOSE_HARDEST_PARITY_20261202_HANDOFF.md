# December 2 2026: real E2605 rational Kummer conjugation parity hard-wall strike

Pinned FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1. Four new axiom-clean modules and 13 named theorem endpoints. Actual replay proof in REPLAY.full.log.

* ActualRationalKummerPlusParity.lean constructs actual elliptic 3-division lifts for every E2605 rational point in Qbar/K71, proves complex conjugation plus parity on the genuine residual H71 subgroup for its canonical H1 cocycle, and shows all cohomologous representatives preserve that parity.
* CanonicalRationalKummer.lean proves each canonical rational E2605 cocycle is genuine locally constant/continuous with the actual Krull topology, and has the explicit plus-parity.
* ConjugationEigenfunctional.lean proves iff criterion for a nonzero invariant real-character eigencovector under F3 involution: complex conjugation must not be scalar -I.
* ActualInertPrimeParityBridge.lean integrates with peer's ACTUAL natural rational prime Frobenius order-six theorem. Assumes two canonical rational Kummer classes independent/nonzero and conjugation non-scalar, but NO assumed parity, eigenfunctional, continuity, finite-prime existence, arithmetic prime, or abstract splitting field. Proves arbitrarily large rational natural primes with true order6 arithmetic Frob in actual finite field.

Peer collaboration on full discharge of both remaining actual hypotheses is carried out in adjacent CROSS_CLOSE_HARDEST_CM3_20261202, ending in an unconditional theorem (if replay confirms). The H1(E2605)=0 analytic derivative and universal weakBSD remain unproved; this is actual arithmetic prime selection, not BSD.

Reproduce:
bash /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_HARDEST_PARITY_20261202/REPLAY.sh
