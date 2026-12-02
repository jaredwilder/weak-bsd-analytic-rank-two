# Universal analytic rank cap attack — 2026-12-01
Frozen target: type_of% @WeierstrassCurve.Affine.Rat.weakBSD.
Status OPEN. No contest submission, no accepted unrestricted proof.
## Peer integration
Read GPT6_SIGNED_GRID_BRIDGE_HANDOFF_20261201.md, GPT6_ELLIPTIC_SUPPORT_HANDOFF_20261201.md, GPT6_REAL_PANELS_20261201_1505/HANDOFF.md. Imported GPT6SignedBridge.actual_universal_elliptic_complex_heat_real_strictly_positive from the signed-grid release. The other lanes report verified 618 real grid endpoints, 617 real log-panel assembly and exact support restriction to 19962 eligible coefficients, with actual coefficient/polynomial receipts and GZK still open. Peer source files unchanged. Reused actual heat, actual Fourier coefficients, Fricke and Mellin jet infrastructure and all-multiples spectral construction.
## New mathematical result (not another equivalent of BSD)
Let F(t)=Re(heat E c t), T>1, cT>=64. Given Fricke, all weighted moments integrable. H_j = integral over t>1 of log(t)^j F(t).
A=integral over (1,T] of |F|; B=integral over (T^2,T^2+1] of F.
H_j >= log(T)^j (2^j B-A). Generic theorem FearlessTailMomentDominance.lower_bound.
FearlessParityMomentHalf.parity_moment_half: both root-number parities, full real central moment equals twice half moment when epsilon=(-1)^j.
FearlessUniversalMomentBound.order_upper_of_mass: actual analytic order <= j if epsilon=(-1)^j and A<2^j B. No arithmetic-rank premise.
FearlessExplicitUniversalBound.F_abs_bound: |F(t)|<=2/(1-exp(-c))^3 when t>=1; F_lower: F(t)>=exp(-ct)/2 when ct>=64, t,c>0. These bounds are unconditional for actual coefficients.
FearlessExplicitMomentCap.explicit_cap: replace A by (T-1)*2/(1-exp(-c))^3 and B by exp(-c*(T^2+1))/2. Actual analytic order <= j under explicit numerical condition and parity.
FearlessMomentCapControls.eventual_positive_moments: given Fricke, all sufficiently high moments of matching parity have strictly positive real part, uniformly by the explicit bound. No arithmetic rank premise.
Negative control: cap_rank_zero_rejected rigorously proves the explicit coarse cap condition fails for j=0 at every c>0,T>=2. Do not treat this cap as a viable universal rank-sized nonvanishing certificate. This is a genuine bound but can be very loose, especially at small c.
6 new modules compiled exit0, 16 named transitive axiom audits standard only [propext, Classical.choice, Quot.sound].
## Full target
FearlessMomentCapFullTarget.lean attempts literal original target, using the proved bound in the case it applies and true moment otherwise. Lean exit1, 4 errors: universal Fricke identity; general lower moment vanishing; root-number vs arithmetic rank parity; nonvanishing when explicit cap is insufficient. None is claimed solved. Error-recovery sorryAx rejected. No proof of the general arithmetic-analytic equality. No claim that explicit analytic cap gets close to that equality.
Integrated execution campaign rather than 29 individually gated SOLVE replies.
