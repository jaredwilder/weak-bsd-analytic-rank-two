# ACTUAL E2605 rational Kummer classes: genuine arithmetic separating prime theorem (2026-12-02)

Pinned formal-conjectures git 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Three newly compiled modules, eight named axiom endpoints. Check actual REPLAY.full.log and job exit before declaring replay complete.

## Major actual unconditional proof
ActualE2605K71ArithmeticPrimes.lean constructs actual K71=Q(sqrt(-71)) E2605 rational rank-three Kummer cocycles and scalar evaluation pair from peer module; proves Galois group of actual three-division splitting field F0=L71^actionKernel is continuously equivalent to original residual action kernel; transports true continuous surjective F3² Kummer cocycle evaluations to a group hom on actual Gal(L71/F0), forms genuine finite Galois degree-nine extension N/F0 and a specified normal order-three subgroup of Gal(N/F0), and certifies INFINITELY MANY GENUINE ARITHMETIC PRIME IDEALS in its cubic fixed field with a true order-three Frobenius in the subgroup, with first true projected Kummer evaluation 0 and second nonzero. Prime existence follows from separately Lean-verified special cubic Chebotarev/prime-zeta theorem, not an assumption.

Named unconditional endpoint CrossClosePair.actual_E2605_K71_infinite_arithmetic_separation. Companion CrossClosePair.actual_E2605_K71_arithmetic_prime_evaluations gives true first and second character values at every selected true arithmetic prime and Frobenius. The proof uses Classical.choice to choose provably existing actual rational Kummer cocycles, not to assume existence.

GaloisRestrictionContinuous.lean independently proves a reusable general Krull-topological restriction map continuity for finite intermediate field F/K/L using IntermediateField.finiteDimensional_sup, IntermediateField.extendScalars, FiniteDimensional.right, and actual Krull neighborhood basis. ActualK71GaloisContinuity.lean specializes and proves the real subgroup equivalence is continuous. All eight theorem endpoint audits only standard propext, Classical.choice, Quot.sound.

## Strict limitations
The proven selected prime ideals lie in a finite cubic extension of the E2605 residual splitting field F0, not necessarily degree-one primes over K71 or rational primes, nor Heegner/Kolyvagin primes satisfying all desired inertness and conductor congruences. The finite scalar projection arises from actual rank-three rational Kummer data, but NO actual normalized algebraic Heegner seed has been built, no actual global Selmer/Tate reciprocity rank bound, and no implication H1(E2605)!=0 -> Selmer rank <=2 has been proved. Universal weak BSD remains open. This is a genuine subproblem closure, not overall BSD theorem. No contest PR claimed.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_K71_TRUE_PRIMES_20261202/REPLAY.sh
