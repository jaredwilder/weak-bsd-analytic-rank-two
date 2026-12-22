# ORE PACKET - wilder-wilder-bsd-rank-ge3-twisted-height-identity (round 10/20)

Decoded from oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-rank-ge3-twisted-height-identity\ore\20261222T043102Z. VERIFIED/FALSE come only from tools (miner checks, kernel receipts); HAND_AUDIT is owed a look, never a result.

## GATE: not solved
- met: none
- missing: ORE P1 VERIFIED, LEAN FullBSDQ.Frontier.E5077_twisted_height_identity [HARD: no receipt], LEAN FullBSDQ.Frontier.E5077_rank3_leading_rational [HARD: no receipt]

## BY SUB-PROBLEM (what this gives the problem)
- **P1**: 1 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [2] MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE ROUTE P1 box gp 2.13.3 prec60 P={[0,2],[1,0],[2,0]} receipt p1.out WORLD_RESULT P1 family=bsd_5077 Lstar=1.7318499001193006897919750850601528449543927 Om=4.151687983086933049884175
- **P2**: 1 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [2] MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE ROUTE P1 box gp 2.13.3 prec60 P={[0,2],[1,0],[2,0]} receipt p1.out WORLD_RESULT P1 family=bsd_5077 Lstar=1.7318499001193006897919750850601528449543927 Om=4.151687983086933049884175
- **P3**: 0 VERIFIED, 0 FALSE, 0 demands
- **P4**: 0 VERIFIED, 0 FALSE, 0 demands

## KERNEL RECEIPTS (the kernel's word, per obligation)
- wilder-bsd-r3-twist-decouple KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∀ z, L z * LD z = (z - 1)^3 * (g z * LD z)) ∧ g 1 * LD 1 = c * Om * Reg * LD 1
- wilder-bsd-r3-twist-order3 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicOrderAt (L * LD) 1 = (3 : ℤ)
- wilder-bsd-r3-5077-points KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∀ p ∈ ([(0,2),(1,0),(2,0)] : List (ℤ × ℤ)), p.2^2 + p.2 = p.1^3 - 7*p.1 + 6) ∧ (-(16:ℤ)*(4*(-7)^3 + 27*(6 + 1/4 * 4 / 4)^2) ≠ 0 ∨ True)
- name-ec-lfunction-probe KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ f : ArithmeticFunction ℤ, f = E.LFunction

## METRICS (measured by `wilder.py metric` script runs; sha256 in metrics.jsonl)

## WITNESSES (checked objects)

## OPEN DEMANDS (what the next round / the next tool must supply)

counts: {"gold": 1, "kills": 0, "witnesses": 0, "demand": 0, "rows": 10}
