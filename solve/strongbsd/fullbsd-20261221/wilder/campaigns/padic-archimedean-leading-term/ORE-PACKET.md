# ORE PACKET - wilder-wilder-bsd-padic-archimedean-leading-term (round 50/50)

Decoded from oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-padic-archimedean-leading-term\ore\20261222T102627Z. VERIFIED/FALSE come only from tools (miner checks, kernel receipts); HAND_AUDIT is owed a look, never a result.

## GATE: not solved
- met: none
- missing: ORE P1 VERIFIED, LEAN FullBSDQ.Frontier.E34_padic_regulator_ne_zero [HARD: no receipt], LEAN FullBSDQ.Frontier.E34_pPart_good_ordinary [HARD: no receipt]

## BY SUB-PROBLEM (what this gives the problem)
- **P1**: 3 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [37] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-2P2-P1P2-points KERNEL_CHECKED 2P2=(21025/144, 2964815/1728) ∧ P1+P2=(2178/49, 65472/343) Nonsingular ∧ = Mathlib addY NODE SET GRAM_DATA = {2P1:(353/60)^2, 2P2:(145/12)
  - HAND_AUDIT [36] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-2P1-point-b KERNEL_FAILED unsolved ; cause addY arity (y₁ missing) LEAN_RESULT e34-2P1-point-c KERNEL_CHECKED 2P1 = (124609/3600, -8245727/216000) Nonsingular ∧ = Mathli
  - HAND_AUDIT [33] MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE SHOT e34-ord-general ∀ p prime, p%4=1, p≠17 : (p+1) - (#aff+1) ≠ 0 LEAN_RESULT e34-ord-general KERNEL_CHECKED std axioms ; speaker proof ; #aff = 2|S|+3 ; |Z|=#{0,34,-34}=3 ; |S| e
- **P2**: 3 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [37] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-2P2-P1P2-points KERNEL_CHECKED 2P2=(21025/144, 2964815/1728) ∧ P1+P2=(2178/49, 65472/343) Nonsingular ∧ = Mathlib addY NODE SET GRAM_DATA = {2P1:(353/60)^2, 2P2:(145/12)
  - HAND_AUDIT [36] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-2P1-point-b KERNEL_FAILED unsolved ; cause addY arity (y₁ missing) LEAN_RESULT e34-2P1-point-c KERNEL_CHECKED 2P1 = (124609/3600, -8245727/216000) Nonsingular ∧ = Mathli
  - HAND_AUDIT [40] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-disc-j1728 KERNEL_FAILED synthInstance IsElliptic for j LEAN_RESULT e34-disc KERNEL_CHECKED Δ(E34) = 2^12·17^6 ∧ c₄ = 48·1156 ⇒ good reduction ∀ p ∉ {2,17} NODE SET BAD 
- **P3**: 0 VERIFIED, 0 FALSE, 0 demands
- **P4**: 1 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [38] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT e34-nonanomalous-ord KERNEL_CHECKED ∀ p ∈ ORD<100 : a_p ≢ 1 mod p ∧ p ∤ #E(F_p) NODE CLAIM non-anomalous ORD<100 ⇒ α_p ≢ 1 mod p ⇒ 𝓔_p = (1-1/α_p)^2 p-adic unit ⇒ v_p(𝓔_p) =

## KERNEL RECEIPTS (the kernel's word, per obligation)
- e34-ap-ord-5-13 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 7) ∧ ((Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 19)
- e34-ap-ord-5-13 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 7) ∧ ((Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 19)
- e34-gens-oncurve-f29 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((120:ℤ)^2 = (-16)^3 - 1156*(-16)) ∧ ((48:ℤ)^2 = (-2)^3 - 1156*(-2)) ∧ ((Finset.univ.filter (fun xy : ZMod 29 × ZMod 29 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 39)
- E34_padic_regulator_ne_zero KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: R5 ≠ 0 ∧ R13 ≠ 0 ∧ R29 ≠ 0 ∧ R37 ≠ 0 ∧ R41 ≠ 0 ∧ R53 ≠ 0 ∧ R61 ≠ 0 ∧ R73 ≠ 0 ∧ R89 ≠ 0 ∧ R97 ≠ 0
- e34-regp-digit-cert KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((3*5^2 + 4*5^3 : ℕ) % 5^2 = 0 ∧ (3*5^2 + 4*5^3 : ℕ) % 5^3 ≠ 0) ∧ ((7*13^2 + 11*13^3 : ℕ) % 13^2 = 0 ∧ (7*13^2 + 11*13^3 : ℕ) % 13^3 ≠ 0) ∧ ((7*29^2 + 26*29^3 : ℕ) % 29^2 = 0 ∧ (7*29^2 + 26*29^3 : ℕ) 
- E34_pPart_good_ordinary KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ p ∈ ({5,13,29,37,41,53,61,73,89,97} : Finset ℕ), padicValRat p q = padicValRat p (Sha:ℚ) + padicValRat p (32:ℚ) - 2 * padicValRat p (4:ℚ)
- e34-gens-nonsingular-W KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (-16) 120) ∧ (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0,
- e34-ap-ord-37-41 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 37 × ZMod 37 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 39) ∧ ((Finset.univ.filter (fun xy : ZMod 41 × ZMod 41 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 51)
- E34_pPart_stack_hole UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ∀ p : ℕ, p.Prime → padicValRat p q = (padicValNat p (Nat.card E.tateShafarevich) : ℤ) + padicValNat p E.toProjective.tamagawaProduct - 2 * padicValNat p (Nat.card (AddCommGroup.torsion E.Point))
- e34-double-P1-x KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addX (-16) (-16) ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-16) (-
- e34-double-P2-sum-x KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addX (-2) (-2) ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-2) (-2) 
- e34-2P1-on-curve KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).Nonsingular (124609/3600) ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addY 
- e34-two-torsion KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (0) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve 
- e34-ap-ord-53-61 KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 53 × ZMod 53 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 67) ∧ ((Finset.univ.filter (fun xy : ZMod 61 × ZMod 61 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 71)
- e34-ap-ord-53 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 53 × ZMod 53 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 67)
- e34-ap-ord-53 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 53 × ZMod 53 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 67)
- e34-ap-ord-61 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 61 × ZMod 61 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 71)
- e34-ap-ord-73 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 73 × ZMod 73 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 67)
- e34-ap-ord-89 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ((Finset.univ.filter (fun xy : ZMod 89 × ZMod 89 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 79)
- e34-ap-ord-97 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ((Finset.univ.filter (fun xy : ZMod 97 × ZMod 97 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 115)
- e34-ap-ord-61 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 61 × ZMod 61 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 71)
- e34-ap-ord-73 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((Finset.univ.filter (fun xy : ZMod 73 × ZMod 73 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 67)
- e34-ap-ord-89 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ((Finset.univ.filter (fun xy : ZMod 89 × ZMod 89 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 79)
- e34-ap-ord-97 UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ((Finset.univ.filter (fun xy : ZMod 97 × ZMod 97 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 115)
- e34-ap-ord-89-sum NO_KERNEL_BACKEND (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod 89, (Finset.univ.filter (fun y : ZMod 89 => y^2 = x^3 - 1156*x)).card) = 79
- e34-ap-ord-89-sum KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod 89, (Finset.univ.filter (fun y : ZMod 89 => y^2 = x^3 - 1156*x)).card) = 79
- e34-ap-ord-97-sum KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod 97, (Finset.univ.filter (fun y : ZMod 97 => y^2 = x^3 - 1156*x)).card) = 115
- e34-cm-supersingular-count KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - A*x)).card : ℤ)) = p
- e34-cm-supersingular-count KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - A*x)).card : ℤ)) = p
- e34-ap-zero-ss KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) = p ∧ (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) 
- e34-ord-skeleton KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) ≠ 0
- e34-ord-skeleton2 KERNEL_CHECKED_WITH_DECLARED_SORRY (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) ≠ 0
- e34-ord-general KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) ≠ 0
- e34-ord-general KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) ≠ 0
- e34-ord-general KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1) ≠ 0
- e34-four-divides-Np KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (4 : ℤ) ∣ ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1)
- e34-2P1-point KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (124609/3600) (-8245727/216000) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ 
- e34-2P1-point KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (124609/3600) (-8245727/216000) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ 
- e34-2P1-point KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (124609/3600) (-8245727/216000) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ 
- e34-2P1-point-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (124609/3600) (-8245727/216000) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ 
- e34-2P1-point-c KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (124609/3600) (-8245727/216000) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ 
- e34-2P2-P1P2-points KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (21025/144) (2964815/1728) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0}
- e34-nonanomalous-ord KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((-2:ℤ) - 1) % 5 ≠ 0 ∧ (((5:ℤ) + 1 - (-2)) % 5 ≠ 0) ∧ ((-6:ℤ) - 1) % 13 ≠ 0 ∧ (((13:ℤ) + 1 - (-6)) % 13 ≠ 0) ∧ ((-10:ℤ) - 1) % 29 ≠ 0 ∧ (((29:ℤ) + 1 - (-10)) % 29 ≠ 0) ∧ ((-2:ℤ) - 1) % 37 ≠ 0 ∧ (((37:
- e34-disc-j1728 KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).Δ = 2^12 * 17^6 ∧ ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).j = 1728
- e34-disc KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).Δ = 2^12 * 17^6 ∧ ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).c₄ = 48 * 1156
- e34-four-divides-Np-all KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: (4 : ℤ) ∣ ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1)
- e34-descent-classes KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-1 : ℚ) ∧ ¬ IsSquare (-2 : ℚ) ∧ ¬ IsSquare (17 : ℚ) ∧ ¬ IsSquare (34 : ℚ)
- e34-descent-classes KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-1 : ℚ) ∧ ¬ IsSquare (-2 : ℚ) ∧ ¬ IsSquare (17 : ℚ) ∧ ¬ IsSquare (34 : ℚ)
- e34-descent-classes-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-1 : ℚ) ∧ ¬ IsSquare (-2 : ℚ) ∧ ¬ IsSquare (17 : ℚ) ∧ ¬ IsSquare (34 : ℚ)
- e34-P2-comparison-shape KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: padicValRat p q = padicValRat p Sha + padicValRat p tam - 2 * padicValRat p tors
- e34-ap-2mod4 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ((p : ℤ) + 1 - ((∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y^2 = x^3 - 1156*x)).card : ℤ)) + 1)) % 4 = 2
- E34_pPart_stack_hole UNDECIDED_RESOURCE (root@ssh2.vast.ai) axioms=[]
  conclusion: ∀ p : ℕ, p.Prime → padicValRat p q = (padicValNat p (Nat.card E.tateShafarevich) : ℤ) + padicValNat p E.toProjective.tamagawaProduct - 2 * padicValNat p (Nat.card (AddCommGroup.torsion E.Point))
- e34-plog-term-val KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (k : ℤ) = padicValRat p ((p : ℚ)^k / k)
- e34-plog-term-val KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (k : ℤ) = padicValRat p ((p : ℚ)^k / k)
- e34-plog-term-val-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: (k : ℤ) = padicValRat p ((p : ℚ)^k / k)

## METRICS (measured by `wilder.py metric` script runs; sha256 in metrics.jsonl)
- e34_ord_primes_regp_nonzero = 10 (box:ssh2.vast.ai:14146, oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-padic-archimedean-leading-term\metric_regp.py)
- ord_primes = 10 (box:ssh2.vast.ai:14146, oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-padic-archimedean-leading-term\metric_regp.py)

## WITNESSES (checked objects)

## OPEN DEMANDS (what the next round / the next tool must supply)

counts: {"gold": 10, "kills": 0, "witnesses": 0, "demand": 0, "rows": 50}
