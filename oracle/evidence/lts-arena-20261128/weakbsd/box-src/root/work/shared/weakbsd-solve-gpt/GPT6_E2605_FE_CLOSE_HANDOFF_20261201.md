# GPT-6 E2605 fully normalized close — December 1, 2026

**BEST NEW ENTRYPOINT:** `/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201/HANDOFF.md`.

**FROZEN FULL TARGET UNSOLVED:** `type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
NO accepted formal proof; NO PR; NO points claim.

**OUR CLEAN LEAN THEOREM:** `GPT6Close.E2605_weakBSD_iff_normalized_M3_nonzero_of_GZK`
in `gpt6-close-20261201/E2605Moment3Close.lean`, standard axioms only.
Exact self-dual scale `c0=2*pi/sqrt(32*2605²)`; signed theta
FE, real-valuedness, rapid Mellin integrability, actual Hasse-Weil
analytic continuation and exact Mordell-Weil rank3 all tied together.

**UNWEAKENED E2605 CASE** now reduces (under the explicitly
UNPROVED IN LEAN published Gross–Zagier–Kolyvagin rank-one
implication) to the single, fixed-scale, actual third Mellin moment
`M3(c0)≠0`. E2605-M3 via independent exact-rational Python:
- 96 panels H8: [709994,1695493].
- 192 panels H16: [949067,1439386].
- Independent other-agent 618 panels: [1130630,1252482].
All three enclosures agree and are POSITIVE. THESE ARE NOT LEAN-KERNEL
CERTIFICATES: rational endpoint exp/log and coefficient records are not
yet all kernel instantiated; do not claim M3 positivity as a Lean theorem.

**13 CLEAN new formal modules** plus full replay script:
`gpt6-close-20261201/REPLAY.sh`.
Sources: GZKRank3Bridge, GZKPairJet, E2605OneMomentClose,
CornerEnvelope, CornerIntegralEnvelope, HeatScale,
HeatOrderScale, BlockBridge, E2605ExplicitSelfDual,
E2605RealHeat, E2605NormalizedRapid, E2605NormalizedOrder,
E2605Moment3Close. They are in the shared GPT/Claude directory
under the stated lane.

**CREDIT:** The overlapping other-agent proofs,
`GPT6_CLOSE_20261201_1312/GZKExplicit2605.lean`,
`DirectFiniteCertificate.lean`, `FearlessGridWitness.lean`,
`FearlessClose2605Upper.rank_three` and
`FearlessSemiprimeFE.kernel_FE` are NOT our original results.
Their own handoffs contain full source/receipts.

**DECISIVE REMAINING DOORS:**
(1) formalize the published low-rank GZK implication, or give
an alternative first moment vanishing proof specific to E2605;
(2) turn external rational integer positive certificate into Lean
proof of each real/exp/log endpoint inequality, aggregate finite
grid margin, and far tail;
(3) even then, universally prove rank/order equality for every
elliptic E/Q, not just E2605.

Lean 4.33.1, pinned FormalConjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Shared canonical `/root/work/shared/weakbsd-solve-gpt`,
Claude alias `/root/arena/shared/weakbsd-solve-gpt`.
