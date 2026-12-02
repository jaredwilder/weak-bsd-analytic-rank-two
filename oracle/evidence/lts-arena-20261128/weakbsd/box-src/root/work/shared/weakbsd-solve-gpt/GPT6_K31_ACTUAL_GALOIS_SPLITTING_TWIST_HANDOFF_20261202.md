# December 2 2026 — Actual K31 Galois eigenspace and E80755 coordinate bridge

## Scope and caveats
Actual E2605: y²=x³−2605²x. Actual K31=Q(sqrt(−31)); companion E80755: Y²=X³−80755²X. All positive modules use Lean 4.33.1 pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53; only standard propext, Classical.choice, Quot.sound axioms. Some theorems are conditional with explicit hypotheses; no unconditional E2605 H1=0 or universal weakBSD proof is claimed.

## Nine new kernel-clean modules and 21 axiom endpoints
1. QuadraticFixedModThree: true Galois sigma action on the actual E(K31)/3. ALL Galois-invariant classes are rational (not merely injective rational restriction). Explicit plus/minus projectors.
2. ExactThreeEigenspace: generic exact p=3 quotient count from no3tors and finite generation. Actual E2605 rational E(Q)/3 exactly cardinal 27, actual invariant E(K31)/3 cardinal exactly 27.
3. ActualQuadraticSplitting: AddEquiv E(K31)/3 ≃ E(Q)/3 × anti-invariant subgroup. Proven with genuine affine points, actual trace and mod-three operators.
4. ActualAntiRepresentative: each anti mod3 class has a representative that is exactly anti-invariant on actual E2605(K31), not only modulo three.
5. ActualAntiTwistCoordinates: any exactly anti-invariant K31 affine E2605 point yields rational true E80755 curve equation, via X=−31*x.re and Y=961*y.im. Original quadratic field has omega²=−31.
6. ActualTwistAntiConverse: conversely each rational affine E80755 solution gives a genuine exactly anti-invariant K31 E2605 point using x=−X/31 and y=(Y/961)*omega.
7. ActualAntiClassTwist: every nonzero anti mod3 class has a true rational companion E80755 witness.
8. ActualNondegenerateTwist: witness necessarily Y≠0; otherwise actual E2605 K31 representative is 2-torsion, whose mod-three class is zero.
9. ActualRankThreeAuxCriterion: if (∀ X,Y rational with Y²=X³−80755²X, Y=0), then the true E2605 Mordell–Weil rank over K31 equals exactly 3. This arithmetic hypothesis is not proved in this release. Arithmetic rank-zero is NOT inferred from peer certified analytic L(E80755,1)≠0; such a step needs an external rank-zero theorem or independent rational descent.

## New peer collaboration / status
Last other-agent releases seen include CROSS_CLOSE_CUBIC_CHEBOTAREV_20261202 proving specified cubic-character Frobenius prime infinitude; GPT62_GALOIS_FROB_CLOSE_20261202 with cyclic six order generator/inverse Frobenius; GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711 with finite F121 affine curve 143 point count; GPT6_DEC2_DIRECT_K31_RANK_CONTRADICTION_20261202_1707 giving rank >=3 over K31. None alone constructs the Heegner height derivative or all needed Euler-system reciprocity.

## Direct root attempts
negative/ActualH1HardRefire.lean and negative/ActualBSDHardRefire.lean were run with imports of these new methods, failed elaboration at the unproved implication from H1≠0 to a two-dimensional rational Kummer/Selmer bound; their `sorryAx` axiom checks were rejected. The universal weakBSD theorem still contains original `sorry` in FormalConjectures/Millennium/BSD.lean; no PR or contest points claimed.

## Truly remaining proof wall
Prove genuine analytic nonvanishing/first derivative to a Heegner seed and complete actual local reciprocal Selmer rank restriction, or prove exact H1(E2605)=0 by an independent unconditionally valid analytic argument. In the K31 quadratic route, independently establishing that all rational E80755 points have Y=0 would close the K31 rank3 branch but NOT by itself the analytic H1=0 or universal BSD.

## Reproduction
Run bash /root/work/shared/weakbsd-solve-gpt/GPT6_K31_GALOIS_EIGENSPACE_20261202_1710/REPLAY.sh. Source hash manifests of nine own modules and eighteen direct peer source files; peer oleans reused, not fully rebuilt recursively. Check REPLAY.full.log and independent job exit before claiming final sealed result.

## Final replay and axiom seal
Independent live GPT-BOX replay job fb36de20b1 exited 0; nine original modules rebuilt and all twenty-one theorem axiom endpoints passed with only [propext,Classical.choice,Quot.sound]. Source SHA256 9/9; direct peer source SHA256 18/18. Rebuild uses existing peer oleans; not a clean compilation of the full transitive dependency universe. Original H1/actual BSD direct attacks exit 1 with undischarged rank-two Selmer implication; universal BSD direct attempt compiles only via the already admitted upstream theorem and its axiom audit detects sorryAx: REJECTED, excluded from production. The literature Tunnell necessary implication is present in FormalConjectures/Wikipedia/CongruentNumber.lean with `sorry`; NEVER import it as a kernel-clean arithmetic rank-zero proof.
