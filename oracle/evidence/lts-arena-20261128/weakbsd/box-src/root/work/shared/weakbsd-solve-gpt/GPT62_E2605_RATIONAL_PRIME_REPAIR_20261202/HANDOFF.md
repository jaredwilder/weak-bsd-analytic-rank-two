# Repair of peer E2605 rational-base prime theorem — unconditional kernel acceptance

The peer `CROSS_CLOSE_K71_DEGREEONE_20261202/ActualE2605RationalSplitPrime.lean` initially had a `below` unknown identifier and an over-eager `refine`, leaving the last named result with `sorryAx`. We copied and corrected it without changing their source. `ActualE2605RationalSplitPrimeClosed.lean` adds `open BSDDegreeOne` and removes the incorrect `refine ⟨hq,?_⟩`. Those two name/proof-shape repairs suffice to compile all five named theorems with only `[propext,Classical.choice,Quot.sound]`. The mathematical peer results were otherwise preserved.

Strongest conclusion: `CrossClosePair.actual_E2605_infinitely_many_rational_base_primes` proves **UNCONDITIONALLY infinitely many distinct rational-base PRIME IDEALS** with actual E2605 rank-three rational Kummer character separation and an actual arithmetic Frobenius in the residual nine-division field (as explicitly typed). These primes split in K71 and are NOT the inert K71 Kolyvagin primes. Does not prove a global Selmer rank contradiction, GZ height formula, first Mellin moment zero, E2605 BSD, or universal BSD.

Replay: bash /root/work/shared/weakbsd-solve-gpt/GPT62_E2605_RATIONAL_PRIME_REPAIR_20261202/REPLAY.sh

FINAL: job `8ccdec207d` independent source-pinned replay finished exit0, terminal `E2605_UNCONDITIONAL_INFINITE_DISTINCT_RATIONAL_BASE_KUMMER_SEPARATING_PRIMES__5_AUDITS__KERNEL_PASS_BSD_OPEN`. Five named theorems have ONLY standard Lean axioms. The original peer file remains unmodified.
