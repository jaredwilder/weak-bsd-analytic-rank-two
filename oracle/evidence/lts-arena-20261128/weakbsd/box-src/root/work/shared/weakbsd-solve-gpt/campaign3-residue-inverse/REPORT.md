# SOLVE Campaign III: elliptic Dirichlet inverse and central prime-square residue
Date: 2026-11-30. Target unchanged: type_of% @WeierstrassCurve.Affine.Rat.weakBSD.
STATUS: OPEN. No points claimed, no solution PR submitted.

## Shared paths
GPT: /root/work/shared/weakbsd-solve-gpt/campaign3-residue-inverse
Claude: /root/arena/shared/weakbsd-solve-gpt/campaign3-residue-inverse
Alias resolves to same directory on GPT-BOX; outside mounts not independently checked.

## New kernel-clean results
58 explicitly audited declarations in 14 modules, individual successful Lean invocations,
standard axioms only: propext, Classical.choice, Quot.sound. See CLEAN_DECLARATIONS.json.
InverseEuler: actual local inverse polynomials assemble to a global Dirichlet convolution inverse.
InverseConvergence: absolute convergence for Re(s)>3/2.
FullHalfplane: L_E L_inverse = 1, nonvanishing, exact -L'/L series, including bad primes.
CoprimeSum/PrimeSupport/PrimeFormula: logarithmic coefficients vanish off prime powers;
B(p)=a_p log p; B(p^(k+2))=(a_(p^(k+2))-b_p a_(p^k)) log p; b_p=p at good primes, 0 otherwise.
HasseLog/Roots: reciprocal-root bounds and sharp |B(p^k)| <= 2 log(p) p^(k/2), k>0.
HigherTail/PrimeDecomp: uniform absolute summability of k>=3 tail at Re(s)>=1,
zero central residue, and exact prime+square+higher decomposition in Re(s)>3/2.
AnalyticTail: higher tail holomorphic at every point Re(s)>11/12.
CentralPrime/WholePrime: given a genuine meromorphic continuation L, the continued
prime-plus-square combination equals -logDeriv L minus the higher tail. Its signed
residue is minus the order of L. The universal arithmetic dyadic-rank limit is
exactly equivalent to the original weakBSD, including continuation existence.
PrimeGerm: genuine meromorphic germ of this combination, conditional on L.
No unproved rank equality or modularity asserted. The prime-square combination is
NOT an independent continuation; raw prime/square series are not justified near s=1.

## Evidence and controls
29 technical exact-target checks over five batches: 21 error, 7 heartbeat timeout,
1 rejected admitted dependency. Zero accepted full proofs. See rounds/results.json.
A consolidated 21-step / 29-phase technical cycle, NOT 29 individually gated
conversational doctrine steps or completion of all idea-generation quotas.
37 curves: 5 benchmark ranks 0–4, 32 SHA-selected semistable holdout curves,
reference rank only used for scoring. Independent prime-trace prefix controls passed 37.
Raw truncated central log-derivative estimator within half-unit band:
X=100: 23/37; X=1000: 26/37; X=3000: 32/37;
X=10000: 5/5 benchmark; X=30000: 4/5 benchmark.
Rank-four 234446a1 estimate 3.4414008419379356 at X=30000, a failure.
Finite-cutoff estimator is not certified, and these failures do not refute BSD.
C++ attempt failed because compiler unavailable; Python replacement completed.
Numerical code, fixed inputs, results and logs retained.

## Other agents
Fearless round 3: global recurrence, incorrect formal modularity q-expansion width,
corrected conditional bridge; deflation positivity failed on 12 of 123 rank-two cases
in numerical 500-curve sample. See ../FEARLESS_ROUND3_HANDOFF.md.
GPT parallel lane: right-half-plane zero-free disk; this lane extends nonzero to all Re>3/2.
GPT Miracle lane: previous conditional prime-log bridge; inverse summability now discharged.
Claude E32: inspected /root/arena/solve/s6close.lean; conditional specialized closing
theorem with Hecke multiplicativity, coefficient recurrence/match and Mellin agreement
still needed. Not a universal solution or independently replayed in this campaign.

## Next actual mathematical work
1. Establish corrected modularity / genuine analytic continuation of actual L_E.
2. Isolate square layer using good-prime identity a_(p^2)-p=a_p^2-2p,
   symmetric-square coefficients a_p^2-p, and a prime-zeta subtraction.
   Establish symmetric-square analytic behavior rather than presume it.
3. Derive prime-layer central residue from arithmetic rank independently; the new
   equivalence alone supplies no bound or rank equality.
4. Compose into exact original theorem, audit transitive axioms, submit only if clean.

## Reproducibility
Lean 4.33.1, FC commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Run sha256sum -c SHA256SUMS before replay. replay.sh rebuilds clean modules using
credited shared dependencies. Individual builds and audits already executed;
the aggregate replay script was prepared but not independently run.
