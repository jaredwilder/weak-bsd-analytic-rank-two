# ORE PACKET - wilder-wilder-bsd-rank2-twisted-height-identity (round 15/20)

Decoded from oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-rank2-twisted-height-identity\ore\20261222T105536Z. VERIFIED/FALSE come only from tools (miner checks, kernel receipts); HAND_AUDIT is owed a look, never a result.

## GATE: not solved
- met: ORE P1 VERIFIED
- missing: LEAN FullBSDQ.Frontier.E34_twisted_height_identity (cable receipt KERNEL_CHECKED_WITH_DECLARED_SORRY, NOT kernel-checked) [HARD: automation probe not run (kernel the statement as 'FullBSDQ.Frontier.E34_twisted_height_identity--autoprobe' with proof `by first | simp_all | linarith | nlinarith | omega | aesop | norm_num | decide | positivity`)], LEAN FullBSDQ.Frontier.E34_rank2_leading_rational (cable receipt KERNEL_FAILED, NOT kernel-checked) [HARD: automation probe not run (kernel the statement as 'FullBSDQ.Frontier.E34_rank2_leading_rational--autoprobe' with proof `by first | simp_all | linarith | nlinarith | omega | aesop | norm_num | decide | positivity`)]

## BY SUB-PROBLEM (what this gives the problem)
- **P1**: 1 VERIFIED, 0 FALSE, 0 demands
  - VERIFIED [8] MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE ROUTE hypothesis-free arithmetic data of E34 : 2-torsion and discriminant LEAN_RESULT wilder-bsd-r2-E34-2torsion-disc KERNEL_CHECKED hypotheses=[] ; (0,0),(34,0),(-34,0) on E34 ; D
- **P2**: 0 VERIFIED, 0 FALSE, 0 demands
- **P3**: 0 VERIFIED, 0 FALSE, 0 demands
- **P4**: 0 VERIFIED, 0 FALSE, 0 demands
- **P5**: 0 VERIFIED, 0 FALSE, 0 demands

## KERNEL RECEIPTS (the kernel's word, per obligation)
- wilder-bsd-r2-twist-prodrule KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: HasDerivAt (fun x => f1 x * g x + f x * g1 x) (f2 a * g a + f1 a * g1 a + f1 a * g1 a + f a * 0) a → f2 a * g a + f1 a * g1 a + f1 a * g1 a + f a * 0 = f2 a * g a
- wilder-bsd-r2-twist-secondderiv KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: HasDerivAt (fun x => f1 x * g x + f x * g1 x) (f2 a * g a) a
- wilder-bsd-r2-E34-twisted-of-rat-c2 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ c : ℚ, HasDerivAt (fun s => LE1 s * LD s + LE s * LD1 s) ((c : ℂ) * Ω * Reg * LD 1) 1 ∧ ∀ s, HasDerivAt (fun s => LE s * LD s) (LE1 s * LD s + LE s * LD1 s) s
- wilder-bsd-r2-reg-index-law KERNEL_FAILED (root@ssh2.vast.ai) axioms=[]
  conclusion: (M.map (Int.cast : ℤ → ℝ))ᵀ * G * M.map (Int.cast : ℤ → ℝ) |>.det = ((M.det : ℤ) : ℝ) ^ 2 * G.det
- wilder-bsd-r2-E34-gens-on-curve KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((120:ℤ)^2 = (-16)^3 - 1156*(-16)) ∧ ((48:ℤ)^2 = (-2)^3 - 1156*(-2)) ∧ ((-16:ℤ) + 2 ≠ 0)
- wilder-bsd-r2-E34-2torsion-disc KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((0:ℤ)^3 - 1156*0 = 0) ∧ ((34:ℤ)^3 - 1156*34 = 0) ∧ ((-34:ℤ)^3 - 1156*(-34) = 0) ∧ (-16 * (4 * (-1156:ℤ)^3) = 98867482624)
- wilder-bsd-r2-E34-descent-Q KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (-2:ℤ) = -2 * 1^2 ∧ (-2:ℤ) - 34 = -1 * 6^2 ∧ (-2:ℤ) + 34 = 2 * 4^2
- wilder-bsd-r2-E34-cond KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (18496:ℕ) = 2^6 * 17^2
- wilder-bsd-r2-E41-gens KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((120:ℤ)^2 = (-9)^3 - 1681*(-9)) ∧ ((24360:ℤ)^2 = 841^3 - 1681*841)
- wilder-bsd-r2-E41-cond KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (53792:ℕ) = 2^5 * 41^2
- wilder-bsd-r2-bsd-ratio-E34 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((1:ℚ) * 16 / 4^2 = 1)
- wilder-bsd-r2-E41-2torsion KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((41:ℤ)^3 - 1681*41 = 0) ∧ ((-41:ℤ)^3 - 1681*(-41) = 0)
- wilder-bsd-r2-E41-descent KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (-9:ℤ) = -1 * 3^2 ∧ (-9:ℤ) - 41 = -2 * 5^2 ∧ (841:ℤ) = 29^2 ∧ (841:ℤ) - 41 = 2 * 20^2
- wilder-bsd-r2-omega-ratio-sq KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((4:ℚ) * 82 / 68 = 82 / 17)
- FullBSDQ.Frontier.E34_rank2_leading_rational UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ∃ q : ℚ, meromorphicTrailingCoeffAt L 1 = (q : ℂ) * ((E34 : WeierstrassCurve ℚ).period : ℂ) * (WeierstrassCurve.Affine.Point.regulator E34 : ℂ)
- FullBSDQ.Frontier.E34_twisted_height_identity KERNEL_CHECKED_WITH_DECLARED_SORRY (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∃ c : ℚ, HasDerivAt (fun s => LE1 s * LD s + LE s * LD1 s) ((c : ℂ) * Ω * Reg * LD 1) 1 ∧ ∀ s, HasDerivAt (fun s => LE s * LD s) (LE1 s * LD s + LE s * LD1 s) s
- FullBSDQ.Frontier.E34_rank2_leading_rational UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ∃ q : ℚ, meromorphicTrailingCoeffAt L 1 = (q : ℂ) * ((E34 : WeierstrassCurve ℚ).period : ℂ) * (WeierstrassCurve.Affine.Point.regulator E34 : ℂ)

## METRICS (measured by `wilder.py metric` script runs; sha256 in metrics.jsonl)

## WITNESSES (checked objects)

## OPEN DEMANDS (what the next round / the next tool must supply)

counts: {"gold": 1, "kills": 0, "witnesses": 0, "demand": 0, "rows": 15}
