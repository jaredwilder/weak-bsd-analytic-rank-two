# E41 rank-two integration — actual results

Curve E41: y²=x³−1681x. This is a known classical rank-two example, not a discovery of a new arithmetic fact. New work is the Lean construction assembled from the Claude E13 modules, Claude's e29d descent, Claude js_r5 family FE, Mathlib and GPT consolidation.

## Kernel-clean declarations (standard axioms only)
- FearlessRankCount.two_index_exact: |A/2A| = 2^rank(A) |A[2]| for finitely generated abelian groups.
- FearlessE41.E41_descent_bound16, FearlessE41Rank.quotient_card_exact, FearlessE41Rank.rank_two: 16 exhibited cosets, complete descent upper bound, 4 points in 2-torsion, rank exactly 2.
- FearlessHigherJet.central_jet, exact_order; FearlessClaudeJet.pair_central_jet, forced_parity_jet, close_all_rank: arbitrary-order Mellin jets and weak-BSD closure conditional on exact moments.
- E41T.E41_coeff_match_final and E41_abs_le_sq: all positive coefficients of actual Mathlib E41 L-function match the CM twist, including bad primes.
- FearlessE41Analytic.Fr41_match, Fr41_ser: exact Mellin and q-series identity, entire continuation built by theta blocks.
- FearlessEvenFE.fam_kernel_FE_v8: positive-root-number family FE for every prime n ≡ 1 mod 8. Source contains unrelated historical admitted declarations; this named theorem's transitive axiom audit is clean.
- FearlessE41Wire.evenPair: actual even weight-2 self-dual FEPair of E41.
- FearlessE41Final.even_kernel_certificate, mellin_match, E41_weakBSD_of_two_moments: integrated E41 theorem, CONDITIONAL ONLY on exact zero of zeroth moment and nonzero second moment.
- FearlessE41Close.ternary_complete, tunnell_count_32, tunnell_count_8, tunnell_count_equality: all integer solutions bounded, counts 16 and 32. Tunnell/Waldspurger central-value identity NOT formalized in this work.

## External exact interval receipt
fearless_e41_interval.py uses integer/fraction outward enclosures, Machin pi, bounded Taylor exponential, 1600 lattice coefficients, 3584 panels, explicit series and integral tails. For c=2π/sqrt(53792), f(t)=sum a_n exp(-cnt), integral_1^∞ log(t)^2 f(t) dt in [301,305]. Under established classical functional equation, full second moment twice this. Analytical bounds and interval verification not yet formalized in Lean. Do NOT infer exact central zero from floating point.

Classical route: Tunnell's central-value formula implies L(E41,1)=0 from the counts, independent of BSD. Even FE implies derivative zero; positive second moment gives analytic rank 2. Hence classical proof available using external classical theorem and interval argument; no unconditional E41 Lean proof claimed.

## Remaining
1. Formalize/import genuine Tunnell central-value identity (or direct exact modular-symbol cancellation).
2. Kernel-check integer interval integral enclosure or an analytic positive lower bound.
3. Apply E41_weakBSD_of_two_moments. Universal BSD remains open. FearlessE41WholeAttempt.lean is a failed diagnostic only; exact? on universal target can suggest admitted target and must be rejected.

## Replay
Project /root/arena/slots/fable-bsd/.oma/formal-conjectures; add /root/arena/solve/e13kern/olean, fearless-jet-build, fearless-replay-build to LEAN_PATH. Compile source modules in dependency order: HigherJet, ClaudeJet, RankCount, E41Descent, E41Rank, E41Twist, E41Analytic, EvenFE, E41Close, E41Wire, E41Final. Prefix Fearless for all module names. Original Claude sources unchanged. Each named successful file has a same-name log; use final #print axioms audits, not merely exit codes. E41WholeAttempt intentionally fails. No PR or points claimed.
