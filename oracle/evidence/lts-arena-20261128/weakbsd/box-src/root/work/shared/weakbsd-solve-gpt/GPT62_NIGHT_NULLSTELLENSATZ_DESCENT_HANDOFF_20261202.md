# GPT62 Nullstellensatz / residual selection strike — 2026-12-02 UTC

Status: 13 positive modules independently compiled and replayed (11-module
replay job bd76ccdb2c finished exit 0; two subsequent modules recompiled exit 0).
41 explicitly audited theorem endpoints, only propext, Classical.choice,
Quot.sound. Own and selected direct peer source hashes verified. Neither
unrestricted weak BSD nor special E2605 first moment cancellation is closed.

## New proof mechanisms
- PolynomialTransfer: weak Nullstellensatz transfers any finite-variable
  polynomial equations from a field extension to its algebraically closed base.
- ShortPointGraph, GraphCompleteness: sound and complete polynomial encoding of
  the genuine short Weierstrass addition law, including infinity and both
  tangent and secant branches, with inverse witnesses guarding denominators.
- DivisionTransfer: transfer finite multiplication chains via polynomial systems.
- ActualOddPrimeDescent: actual algebraic closure divisibility for ALL positive
  multipliers on all congruent-number curves, using previous complex
  uniformization. Discharges geometric divisibility in actual E2605 Kummer
  interface at every prime. Conditional descent remains conditional.
- NullResidualThree: nonzero 3-torsion x-coordinate equation
  3*(x^2-a^2)^2=4*a^4. A Galois-stable sign line forces sqrt(3) in base;
  actual E2605[3] has an orbit escaping each nonzero line.
- TorsionCardinal, ActualResidualDimension: p-by-p complex lattice grid
  surjects on p-torsion; algebraic torsion injects into it, cardinal at most p^2.
  Actual mod-3 cardinal 9, dimension 2, independent orbit pair.
- FiniteResidualScalar, ActualResidualScalar: 21 allowed matrices checked by
  decide +kernel; no nonzero invariant line implies -I in image. Actual
  E2605 rational Galois action realizes -I. Peer independently established
  related mod-3 results, and no unique mathematical priority is asserted.
- ActualSahDetection: actual nonzero H1 class has full image on torsion action
  kernel, using peer Sah restriction and orbit argument.
- HeegnerFullResidual: integrates peer actual K31=Q(sqrt(-31)) residual
  representation, no stable line, cardinal 9 and scalar; full image for
  every nonzero class on action kernel and every fixed residual-action coset.
- HeegnerCosetPair: simultaneous nonzero values of any two nonzero F3-linear
  projections of two nonzero classes in ANY prescribed residual-action coset.
  Affine reflection n*m^-1*n handles remaining case; with locally constant
  cocycles a genuine finite normal intermediate extension supports the
  same simultaneous constraints throughout one coset of its fixing subgroup.

## Actual remaining barrier
The abstract coset is not a prime. We have not proved the needed arithmetic
Frobenius realization, local Tate pairings / finite-singular comparison,
Heegner reciprocity, or the nonzero Euler-system seed from nonzero first
moment (nor that a chosen mod-3 seed is nonzero). Infinite eligible primes
from peer Dirichlet theorem do not realize arbitrary prescribed cohomological
cosets by themselves. Correct normalization and Gross-Zagier connection
remain separate gaps. Special E2605 and unrestricted weak BSD remain open.

Both negative closing attempts were repeated importing the latest two
Heegner modules: special target fails on actual DescentData covering rational
Kummer classes under H1 != 0; full target fails on universal Fricke and the
two rank-dependent moment laws. Failed files/logs are excluded from positive
imports; no theorem containing sorryAx is accepted. A native compiler panic
in initial specialized definitions was removed by explicit noncomputable
declarations, with clean subsequent replay. Renamed own ResidualThree to
NullResidualThree to prevent module collision with peer. No native_decide.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/GPT62_NIGHT_NULLSTELLENSATZ_20261202/REPLAY.sh
MODULES.txt (13 positive modules), SHA256SUMS, PEER_SHA256SUMS (selected direct
dependencies; not full transitive manifest), REPLAY.first11.log and last two
individual *.replay.log preserve receipts. REPLAY.full.log records the
original 11-module replay, not an all-13 run. Pinned repo commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
