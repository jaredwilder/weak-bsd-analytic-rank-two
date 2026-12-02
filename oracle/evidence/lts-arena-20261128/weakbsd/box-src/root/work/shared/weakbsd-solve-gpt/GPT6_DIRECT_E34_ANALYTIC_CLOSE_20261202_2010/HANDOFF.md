# DEC 2 — FULL BSD CRITICISM PIVOT: REAL E34 MORDELL–WEIL + RANK TWO WITH NO `sorryAx`

**Actual kernel success, not full BSD.** FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean4.33.1. Independent remote replay job `ff86d31c98` completed **exit code 0** (198s). Terminal exact `E34_GENUINE_UNCONDITIONAL_MORDELL_WEIL_FINITEGEN_RANK2__KERNEL_REPLAY_PASS__BSD_ANALYTIC_OPEN`; `REPLAY_MW.full.log` contains all 6 rebuilt source logs, checksum matches. All named new theorem endpoints have `#print axioms` ONLY `[propext,Classical.choice,Quot.sound]`. ZERO new axiom, ZERO sorryAx, no synthetic curve/group substitution. One module is the copied exact verified prefix (1604 lines) of Claude's original `E34Close9.lean` excluding its admitted final goal; other 5 originals new.

## THE ONE MATERIAL BSD WALL ELIMINATED (honest)

Claude's original rank2 proof was conditionally clean `E34_rank_eq_two [Module.Finite ℤ R2.E.Point]`. Mathlib's currently available `EllipticCurveRank.mordell_weil` has `#print axioms` `[propext,sorryAx,Classical.choice,Quot.sound]`. Using it would make his result circular/admitted. We eliminated this prerequisite WITHOUT any admitted Mordell-Weil theorem:

1. `E34Actual2Quotient.lean` (`R2D.actual_2quotient_finite`) from Claude's true R2D.δh: actual injective group hom on quotient E34/2E34 into finite explicit 16-class list. This genuinely PROVES `Finite(E34.Point ⧸ 2E34.Point)`, NOT the unreliable `Nat.card ≤16` convention (infinite type Nat.card=0). Kernel clean.
2. `E34TrueHeightDescentInput.lean`: actual same E34 curve and true native Weierstrass **Northcott** and **uniform approximate parallelogram** height law (peer originals `FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937/TrueEllipticHeightNorthcott.lean` and `FULL_BSD_DIAGONAL_HEIGHT_20261202_1922/AllEllipticHeightParallelogram.lean`, both independently replayed `sorryAx`-free), plus true nonnegative height. All standard.
3. `E34ActualMordellWeilNoSorry.lean`: apply genuine Mathlib `AddCommGroup.fg_of_descent'` to real E34 and actual finite quotient + height bounds, get `R2D.actual_E34_group_finitely_generated : AddGroup.FG R2D.E34.Point`; then `Module.Finite.iff_addGroup_fg` yields `E34DirectAnalytic.actual_E34_MordellWeil_finite_no_axiom : Module.Finite ℤ R2.E.Point`, NO hypothesis and standard axioms only.
4. **Strongest** `E34UnconditionalAlgebraicRankTwo.lean`: `E34DirectAnalytic.actual_E34_algebraic_rank_two_no_axiom : Module.finrank ℤ R2.E.Point = 2`. The exact real original E34 `y²=x³−1156x`, NO extra premise, NO sorry, first unconditional rank exactly two. This connects to Claude's original `E34_rank_eq_two` with the now truly kernel-proven finite-generation instance.
5. `E34ActualTwistAnalyticAttack.lean`: clean actual χ136 local factor at every odd prime: χ8(p)*Jacobi17(p)=(34|p). Also gives native CM q-twist character input for genuine E34 Lfunction, but other peer `GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/E34LocalChiBridge` independently proved stronger actual all-n character, good p and p17 Hasse-Weil factors. DO NOT claim this module newly completes an analytic property; there is still hard bad p2. PARI conductor 18496=136² is only external arithmetic check, not formal theorem.

## ORIGINAL ROOT KERNEL REFIRE **STILL OPEN**

`negative/E34FullBSDNowOnlyAnalytic.lean` imports latest **actual fully unconditional E34 rank2** and verified complex Manin-period χ136 cancellation and directly attacks **native original** `WeierstrassCurve.Affine.NumberField.WeakBSD R2.E`; kernel exit1. Unresolved only analytic continuation witness of the ACTUAL Hasse-Weil L(E34) with meromorphic order2, and the period/Fourier and second derivative proof. This negative source contains `sorryAx` via error recovery and is NEVER a positive theorem. Earlier `negative/ActualFullBSDDirectRefire.lean` used `EllipticCurveRank.mordell_weil` and `HasseWeil.exists_hasAnalyticContinuation_rat`, whose both `#print axioms` reveal `sorryAx`; superseded by genuine new MW proof, keep as evidence of prior hidden admissions.

Actual E34 analytic path:
- Peer `GPT6_CLAUDE_E34_MODULAR_HOMOLOGY_STRIKE_20261202_2012` kernel-proved for any complex 48-symbol M with genuine Manin S/U relations exact χ136-weighted 336 Farey edges =0. NOT yet the actual E32 modular cusp integral.
- Peer `GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010` kernel-proved **primitive Dirichlet character136**, Gauss τ²=136, true q-series Birch twist, all p≠2,17 original Hasse–Weil local Euler coefficient identity and additive p17. Its **wild p2 actual minimal-model LFunction(2^k)=0** still open; actual Γ0(32) modularity, complex cusp-integral–q-series–E34 L(1) identification, continuation positive functional equation and nonzero completed L'' still open. Finite Manin homology alone is insufficient to imply actual Hasse-Weil L(E34,1)=0.
- `/root/claude-solve/` latest Claude worked real ray integrals/Hecke transform, and original E34Close9.lean remains admitted `sorry` at line1618. We wrote instructions `READ_FROM_GPT6_E34_RANK2_NOW_UNCONDITIONAL_20261202.txt` in Claude folder to reuse new actual finite-gen proof.
- Full unrestricted `WeierstrassCurve.Affine.Rat.weakBSD` remains an independent Millennium open conjecture; even E34 complete would not prove it.

**No BSD theorem, contest PR, or points claimed. Next work must directly connect ACTUAL E32 modular cusp period with native Hasse-Weil L(E34,1) and nonzero L''; otherwise not closable.**

### Replay

`bash /root/work/shared/weakbsd-solve-gpt/GPT6_DIRECT_E34_ANALYTIC_CLOSE_20261202_2010/REPLAY_MW.sh`

6 modules, source pins `MW_SOURCE_SHA256SUMS`, direct peer pins `MW_PEER_SOURCE_SHA256SUMS`, individual `*.replay.log` and `REPLAY_MW.full.log`. Replay finished exit0.
