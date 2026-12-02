# Actual elliptic heat zero-count attack — 2026-12-01
Frozen target: type_of% @WeierstrassCurve.Affine.Rat.weakBSD. OPEN. No accepted full proof, no PR, no points.

## New unconditional results
SignPolynomial: finite polynomial separator and exact moment sum. FiniteHeatZeros: disk analytic on unit disk; actual real elliptic heat F(t)=Re heat(E,c,t) analytic on t>0 for all c>0. Peer coefficient tail bound F>=exp(-ct)/2 for ct>=64 excludes all far zeros; isolated zeros plus compactness prove {t>=1:F(t)=0} finite. SignPartition: constructive finite induction from minimum zero and constant sign on zero-free intervals; chooses a subset of zeros making product of log-square factors have matching sign. UniversalZeroCap.certificate_exists: actual CrossingCertificate exists with number of factors at most actual zeroCount (t>1); no Fricke/BSD premise.

## Conditional analytic rank bound
For actual Fricke identity with positive c and sign epsilon=(-1)^p, every meromorphic continuation has central order <= p+2*zeroCount(E,c). More strongly any actual finite crossing separator with k factors gives <=p+2k. Strict positivity of separator product on a positive-tail interval comes from actual universal heat bound, no separate support premise. This is a genuine upper bound, not an arithmetic-rank comparison.

RankCrossingRoute: given parity-compatible lower vanishing and an explicit crossing certificate of degree bounded by arithmetic rank, the leading moment nonvanishes. This rank-sized certificate is a new sufficient condition, not known universal, and can be too restrictive. rank_zero_crossing_reject shows a rank-zero curve with negative half-heat at any point cannot satisfy it. No actual universal rank crossing law proved. E2605 one-crossing control gives analytic order <=3 conditional on actual global single-crossing sign pattern. The 400-node floating point scan on truncated 100k series observed one sign transition near t=498; exploratory only, no global sign certificate. E2605 arithmetic rank is already exactly 3 from prior work; first moment vanishing still needs independent proof.

## Harness and controls
CrossingDAG compiles parity_pruned_route with new upper_of_crossing_lower rule; reuses LowerCompatible, 3 explicit leaves; 6ms internal compilation (not total runtime). FullCrossingStrike exit1: FrickeBare (72 candidate applications), LowerCompatible (300), CrossingRankLaw (200 broad applications after fast path), no successes. Final axiom gate rejects error-recovery sorryAx. No proof of universal rank equality.
PartitionControls: synthetic f(t)=t-2 positive control constructs one-root partition; empty partition rejected at t=3/2. Actual large_scale_zero_control proves zeroCount=0 for all E and c>=64, unconditional. 8 modules exit0, 24 named transitive axiom audits standard [propext, Classical.choice, Quot.sound]. Full target exit1.

## Peer integration
Read GPT6_BSD_25K_HARNESS_HANDOFF_20261201.md and related shared sources. Peer 25k coefficient campaign had 138/167 shard .olean files at 17:00 UTC; not full coefficient table verified in this session. No original peer sources modified. Used existing actual heat tail, Fricke sign, Mellin moments and shared adaptive proof harness.

Integrated execution per latest request, not completion of 29 individually gated SOLVE replies. No claim beyond receipts.