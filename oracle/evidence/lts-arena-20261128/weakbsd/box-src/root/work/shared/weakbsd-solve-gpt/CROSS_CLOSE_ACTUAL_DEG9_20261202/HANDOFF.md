# Cross-session actual finite Galois degree-nine character quotient and arithmetic prime selection (December 2 2026)

Pinned repository git SHA 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1. Four new axiom-clean modules, fourteen named endpoint #print axioms. See REPLAY.full.log for actual completed replay receipt.

## Exact proven chain
1. ContinuousNineQuotient: Given any genuine number field K, Galois extension/algebraic closure L/K, and a continuous surjective group hom h:Gal(L/K) -> Multiplicative(ZMod3 × ZMod3), its kernel is open, closed and normal in actual Krull topology; its fixed field N is finite Galois over K with [N:K]=9. Theorems quotientField_degree_nine, quotientField_finite, quotientField_galois; no degree or normality assumptions on the quotient.
2. GaloisNineEquiv: genuine induced Gal(N/K) ≃* Multiplicative(ZMod3×ZMod3) using the exact infinite Galois correspondence, not an abstract surrogate.
3. GaloisNineLine: the kernel of the first scalar coordinate is an actual normal order-three subgroup of Gal(N/K), and every nonidentity order-three element of that subgroup has first coordinate zero and second nonzero.
4. ActualNinePrimeSelection: DIRECT INTEGRATION WITH FRESH SPECIALIZED CHEBOTAREV STRIKE CrossCloseCubic.infinitely_frobenius_in_prescribed_normal_three. This proves that infinitely many genuine arithmetic primes of K produce arithmetic Frobenius in Gal(N/K) with first projected cubic character zero and second nonzero. No assumed Chebotarev, prime-existence condition, artificial arithmetic prime, or abstract degree-nine quotient is used once h is given.

## Exact remaining concrete E2605 step
Construct such a continuous surjective pair h from the actual independent K71 or K31 E2605 rational Kummer classes on the residual Galois action kernel, and show that the appropriate fixed field is finite and that the pair is a true continuous hom for its absolute Galois group. Existing GPT62_MORNING_INDEPENDENT_20261202/IndependentProjection.lean supplies actual projected_pair_surj on actionKernel for independent cocycles, and GPT6_DEC2_BSD_GLOBAL_KUMMER_HARDWALL_20261202_1620/ActualRationalContinuousCocycles.lean supplies actual two independent continuous classes. They are NOT YET composed into a map Gal(L/F)->Pair3 in this new module (topological restriction and fixed-field compatibility remain). Even after construction, actual Heegner height/Gross-Zagier plus Euler-system reciprocity and global Selmer dimension<=2 remain essential. No H1(E2605)=0 theorem, no universal BSD, no submission.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_ACTUAL_DEG9_20261202/REPLAY.sh

## Final kernel replay receipt
Job de9e5b3ab0 finished exit0, four new modules rebuilt with fourteen axiom endpoints clean. Four direct peer sources pinned; peer oleans reused without full transitive rebuild.
