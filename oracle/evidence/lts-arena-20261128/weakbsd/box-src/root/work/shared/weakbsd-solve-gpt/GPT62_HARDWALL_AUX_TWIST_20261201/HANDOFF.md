# GPT62 auxiliary twist hard-wall campaign — 2026-12-01

## Actual proof status
Ten new modules individually compiled with standard axioms only. No unconditional
weak BSD proof, either E2605 or unrestricted. Original universal theorem attempted
and rejected; special rank-three exact period attempted and rejected.

## New mathematics
- OddSquarefreeCoeff: removes n=1 mod 4 restriction for all odd squarefree n
  coprime to 3, using the vanishing of the CM coefficients at inert primes.
- OddSquarefreeAnalytic: actual analytic continuation and rapid decay for that family.
- Gauss31: exact inert finite-field norm-form Fourier identity for every primitive
  additive character. Avoid enumerating 80755^2 pairs: row count on F31, then
  orthogonal character sums and invertible rotations.
- Gauss80755: composite norm-form sum using CRT and the peer split-prime 2605 sum.
- CRTNegative: correct CRT lift for n=3 mod 4.
- Twist80755Fricke, Twist80755Kernel: negative mod-4 phase, lattice-fiber reflection,
  true positive theta-block Fricke law.
- Twist80755Actual: transfers to the ACTUAL elliptic Hasse-Weil Fourier function.
- Twist80755Order: actual analytic continuation, finite order, even parity.
- Twist80755CentralSeries: exact termwise integration and positivity -> order 0:
  GPT62AuxTwist.central_order_zero_of_series_pos.
  No external modularity assumption.

## Separate exact arithmetic
central_exact.py generates genuine Gaussian lattice coefficients through 2,400,000
and uses integer outward rounding plus a rigorous quadratic coefficient tail.
The analytic sign is positive. Standard central formula is 2 sum a_n exp(-Cn)/n.
The interval [2.360437,2.363754] encloses that expression using rational
pi bounds, alternating exponential bounds, and geometric tail. This is exact
Python integer arithmetic, NOT a kernel-certified numerical theorem.
C=2*pi/sqrt(32*80755^2). Verified Lean half integral equals the same series
divided by 2*C. To certify order 0, formalize the arithmetic evaluation
and import central_order_zero_of_series_pos.

## Hard-wall route and remaining gap
E80755 is the -31 twist of E2605. In conjunction with peer discriminant -31
Heegner classification, the work enables an independent direct central-value
nonvanishing route without assuming Tunnell-Waldspurger. Need formal Gross-Zagier
and Kolyvagin descent/height control (or an alternative exact cancellation proof).
Neither the auxiliary positivity nor the known rank-three parity is sufficient
to establish the first moment of E2605 exactly zero inside Lean.
The full theorem additionally requires unrestricted rank comparison.
Do not score or submit any failed attempt.

## Replay
bash /root/work/shared/weakbsd-solve-gpt/GPT62_HARDWALL_AUX_TWIST_20261201/REPLAY.sh
Source hashes SHA256SUMS, actual compiler logs and arithmetic replay included.
Credited dependencies: Fearless CM/semiprime, squarefree, explicit 2605,
universal Fricke/moment machinery, GPT6 peer harness and rank-three period bridge.
