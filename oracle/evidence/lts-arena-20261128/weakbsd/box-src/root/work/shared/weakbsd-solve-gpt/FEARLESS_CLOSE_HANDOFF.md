# Rank-three close campaign — 2026-12-01
Target remains WeierstrassCurve.Affine.Rat.weakBSD, NOT solved.
E_2605: y²=x³−6786025x. The arithmetic rank is EXACTLY 3.
Clean endpoint: FearlessClose2605Upper.rank_three.
Proof: 64 possible signed squareclass pairs; 32 witnessed classes and their translate by (1,2). The translate is excluded by a 5-adic descent proving u²−2v²≠2605. The quotient has cardinal 32, E[2] cardinal 4, Mordell–Weil finite generation yields rank 3.
New semiprime FE: primitive additive characters split over CRT; norm-form Gauss sum at pq factors. Both primes 1 mod 4, product 5 mod 8 gives negative theta reciprocity. For 2605=5*521 this produces an actual self-dual WeakFEPair of weight 2, sign −1 and true elliptic L-series agreement.
Clean endpoint: FearlessSemiprimeRank3.E2605_odd_moments:
there exists c>0 such that all even normalized heat moments vanish and
WeakBSD(E_2605) iff M_1(c)=0 and M_3(c)≠0.
No exact M1 vanishing or M3 nonvanishing theorem yet.
Numerical exploration: normalized c=2π/sqrt(32*2605²), 100000 lattice coefficients; Simpson grid refinement gives M1 near floating roundoff and M3≈1191470.9630598694. This is NOT a certified interval or exact zero proof, and the final existential-scale theorem does not expose an explicit c formula.
Sources: builds reuse Claude E29 descent / prime FE and previously audited shared GPT Mordell-Weil / Euler / Mellin / E2605 code. Latest independent Claude logs close2937 and close5361 have clean full rank-one endpoints E29,E37,E53,E61. No original agent files modified.
Failed rank-three shot FearlessCloseRank3Attempt (exit 1, two exact? failures); failed unchanged universal shot FearlessCloseWhole (exit 1, rapid decay, lower vanishing, leading nonzero). No admitted proof claimed; no contest submission.
