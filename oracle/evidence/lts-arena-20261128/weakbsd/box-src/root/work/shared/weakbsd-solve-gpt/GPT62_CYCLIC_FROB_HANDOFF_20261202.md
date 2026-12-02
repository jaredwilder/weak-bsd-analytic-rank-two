# GPT62 cyclic Frobenius arithmetic strike, 2026-12-02

Status: 21 new production Lean modules compiled individually and 31 named endpoints audited, standard axioms only. Source hash manifest and replay supplied. This is not a BSD proof.

## Strongest new results
- PrimeZetaAsymptotic.prime_ratio_tendsto (namespace GPT62Cyclic): for every number field K, the sum of N(p)^(-s) over genuine nonzero prime ideals divided by -log(s-1) tends to 1 from the right.
- SplitPacking.split_packing: d-fold norm-preserving prime splitting contributes at most 1/d of the prime-ideal sum of the upper field.
- SplitAvoidance.simultaneous_avoidance: infinitely many primes avoid the two-fold and three-fold splitting sets.
- FiniteRamification.finite_ramified: finitely many ramified prime ideals for any finite Galois number field extension, using the different ideal.
- DoubleInert.infinitely_double_inert: infinitely many base prime ideals unramified and inert simultaneously in a Galois quadratic and Galois cubic extension.
- SixInert.infinitely_six_inert: for a degree-six Galois extension containing these subextensions, infinitely many unramified base prime ideals have inertia degree six.
- ActualFrobOrder.frob_order_full: actual Mathlib IsArithFrobAt element at a prime of full inertia degree has order equal to extension degree.
- SixFrobenius.infinitely_order_six_frob: infinitely many genuine unramified base primes admit order-six arithmetic Frobenius in the degree-six tower. This does not assume Chebotarev.

## Exact limitation
The base field in the order-six theorem is an arbitrary number field. It does NOT prove that these primes have rational residue degree one, nor that the selected descent quotient and coset meet all the order-six and local congruence requirements. The PrimeFiberBound experiment is not an accepted production module. The general Chebotarev premise in CROSS_CLOSE_ARITHMETIC is not discharged. Do not equate this special relative Frobenius theorem with the complete prime realization theorem.

Peer E80755 analytic rank zero is proven (CROSS_CLOSE_MORNING_20261202/FinalAuxClose.lean). Peer actual product derivative equivalence and K31 twist model are also available. Product-to-basechange Euler factors, normalized Gross-Zagier identity, actual Heegner reciprocity and nonzero seed, global Selmer rank bound remain unresolved.

Both direct kernel attempts are rejected: negative/ActualH1Close.log isolates descent data under H1 nonzero; negative/FullTargetAttempt.log isolates universal Fricke and rank-dependent vanishing/nonvanishing. Neither is imported into production.

Replay: bash /root/work/shared/weakbsd-solve-gpt/GPT62_CYCLIC_FROB_20261202/REPLAY.sh
Compiler pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Check REPLAY.full.log for actual terminal success; replay job 631f60fd0f was started. Individual compile logs and AXIOM_AUDIT.log already establish 21-module/31-endpoint acceptance.
