# ACTUAL E2605 rational Kummer pair to finite arithmetic Galois field — direct new kernel release, 2026-12-02

Pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Four new Lean modules, 13 named theorem endpoints axiom audited. See REPLAY.full.log for actual replay completion and correct exit status.

## Real, new, constructive advances
1. CocyclePairHom: For any genuine group G acting on F3-vector torsion T and two true Mathlib one-cocycles c,d, constructs an **actual multiplicative group hom** actionKernel(G,T) -> Multiplicative(ZMod3×ZMod3) using scalar linear projection l; verifies maps multiplication using the cocycle identity and trivial action on the kernel.
2. ActualK71PairSurjective: Instantiates on the true absolute Gal(Qbar/K71), actual E2605 three-torsion group, actual *rational* Mordell-Weil Kummer classes from peer rank-three module, and a real nonzero residual linear functional. Kernel proves **existence of actual SURJECTIVE pair hom** h:actionKernel(G71,T71)->Multiplicative(ZMod3×ZMod3) without assuming independent classes, residual functional or surjectivity (all discharged by previous rank-three / Sah / no-line lemmas).
3. ActualK71PairContinuous: Proves same h is CONTINUOUS for the actual Krull topology on the residual Galois action kernel, from true locally constant cocycle representatives and trivial/discrete topology on finite torsion. The theorem actual_E2605_K71_continuous_surjective_pair is unconditional and contains no hypotheses.
4. ActualK71ResidualField: Defines TRUE fixed field F0=L71^actionKernel(G71,E2605[3]) over K71, proves residual kernel OPEN/NORMAL/CLOSED, F0 finite-dimensional, F0 Galois over K71 and actually a number field; constructs actual group isomorphism Gal(L71/F0) ≃* actionKernel(G71,T71) and proves it respects the restriction of actual automorphisms.

## Peer integration and exact remaining link
Earlier fresh release CROSS_CLOSE_ACTUAL_DEG9_20261202 constructs an ACTUAL finite Galois degree-nine extension from a continuous surjective hom of Gal(L/F)->(F3)^2 and then proves infinitely many ACTUAL arithmetic Frobenius primes separating the pair without assumed Chebotarev.
THIS release constructs from E2605 the continuous surjective pair on actionKernel G71 and identifies it group-theoretically with Gal(L71/F0), where F0 is a genuine number field. **The ONE missing formal connector to invoke the peer degree-nine prime-selection on the actual E2605 group is proving continuity of this group isomorphism for the Krull topologies and transporting h across it.** Algebraic group isomorphism exists; topological homeomorphism/continuous restrictionScalars theorem is not yet formalized. Do not claim actual arithmetic prime selection for E2605 until that connector has kernel proof. Even after it, analytic-to-Heegner normalization and the global Kolyvagin descent/reciprocity Selmer rank-two bound remain genuinely unproved. Universal weak BSD is separate; no full BSD or E2605 H1=0 theorem is claimed.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_K71_PAIR_20261202/REPLAY.sh
