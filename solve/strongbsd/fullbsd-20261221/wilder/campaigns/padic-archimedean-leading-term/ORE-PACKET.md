# ORE PACKET - wilder-wilder-bsd-padic-archimedean-leading-term (round 5/20)

Decoded from oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-padic-archimedean-leading-term\ore\20261222T040040Z. VERIFIED/FALSE come only from tools (miner checks, kernel receipts); HAND_AUDIT is owed a look, never a result.

## GATE: not solved
- met: none
- missing: ORE P1 VERIFIED, LEAN FullBSDQ.Frontier.E34_padic_regulator_ne_zero [HARD: no receipt], LEAN FullBSDQ.Frontier.E34_pPart_good_ordinary [HARD: no receipt]

## BY SUB-PROBLEM (what this gives the problem)
- **P1**: 0 VERIFIED, 0 FALSE, 0 demands
- **P2**: 0 VERIFIED, 0 FALSE, 0 demands
- **P3**: 0 VERIFIED, 0 FALSE, 0 demands
- **P4**: 0 VERIFIED, 0 FALSE, 0 demands

## KERNEL RECEIPTS (the kernel's word, per obligation)
- e34-ap-ord-5-13 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 7) ∧ ((Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 19)
- e34-ap-ord-5-13 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 7) ∧ ((Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 19)
- e34-gens-oncurve-f29 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((120:ℤ)^2 = (-16)^3 - 1156*(-16)) ∧ ((48:ℤ)^2 = (-2)^3 - 1156*(-2)) ∧ ((Finset.univ.filter (fun xy : ZMod 29 × ZMod 29 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 39)

## METRICS (measured by `wilder.py metric` script runs; sha256 in metrics.jsonl)

## WITNESSES (checked objects)

## OPEN DEMANDS (what the next round / the next tool must supply)

counts: {"gold": 0, "kills": 0, "witnesses": 0, "demand": 0, "rows": 5}
