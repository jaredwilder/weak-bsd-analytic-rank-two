# Fearless family campaign: checked results, not a universal BSD proof

Built on Claude's E13Base/E13D, tb_r2, encoeff, fam_tails and descent proofs, plus the shared GPT absolute convergence, finite-generation and E41 work.

## Kernel-clean endpoints
- FearlessUniversalMellin.heat_match: actual rational Weierstrass L-series is the normalized heat Mellin transform on Re(s)>3/2, for every positive scale.
- FearlessPrimeCoeff.En_coeff_match: prime n=1 mod 4 coefficient match, both signs.
- FearlessPrimeFamily.family_pair / continuation: self-dual FE and entire continuation for prime n=1 mod 4.
- FearlessPrimeOrder.order_and_parity: finite central order, actual heat moments, forced vanishing of the wrong parity; infinite_models_with_continuation.
- FearlessSquarefreeCoeff.En_family_coeff_sqfree and FearlessSquarefreeSeries.En_qseries_positive: composite squarefree coefficients and theta decomposition.
- FearlessSquarefreeAnalytic.continuation: for every squarefree n>1, n=1 mod 4, 3 not dividing n, actual analytic continuation of E_n:y^2=x^3-n^2*x.
- FearlessSquarefreeMoments.heat_rapid / weakBSD_iff_moments: rapid decay at both boundaries, exact all-rank moment iff for that family. No parity claim for composite twists in this file.
- FearlessE2605Descent.E2605D.δh_ker: actual 2-descent kernel equality.
- FearlessE2605Rank.rank_at_least_three: 32 literal rational-point cosets, 2-torsion cardinal <=4, Mordell-Weil and exact index formula. Only lower bound, not exact rank.
- FearlessFamilyRank3.curve: combines that lower bound and genuine analytic continuation.

Every named endpoint above has standard axiom audit [propext, Classical.choice, Quot.sound]. Imported historical family sources may contain unrelated admitted lemmas; do NOT treat entire source trees as sorry-free. Transitive audits of these endpoints are the relevant receipts.

## Open target
FearlessFamilyWholeAttempt.lean is a deliberately failed diagnostic for the unchanged universal Rat.weakBSD type. It reaches two missing goals: rapid heat decay for arbitrary rational elliptic curves and equality of analytic order to Mordell-Weil rank. Its sorryAx from error recovery is NOT acceptable. For the squarefree family, the first is closed; exact arithmetic-to-central-moment equality remains open. E2605 upper rank bound and exact analytic order are unproved in this campaign. No competition submission or solved status claimed.

## Replay
Use project /root/arena/slots/fable-bsd/.oma/formal-conjectures and the existing shared dependency oleans. See FEARLESS_FAMILY_REPLAY.sh. Full target diagnostic expected exit 1. The endpoint modules compiled with exit 0.
