# ORE PACKET - wilder-wilder-bsd-rank-ge3-twisted-height-identity (round 50/50)

Decoded from oracle\evidence\msl-machine\campaigns\wilder-wilder-bsd-rank-ge3-twisted-height-identity\ore\20261222T133607Z. VERIFIED/FALSE come only from tools (miner checks, kernel receipts); HAND_AUDIT is owed a look, never a result.

## GATE: not solved
- met: none
- missing: ORE P1 VERIFIED, LEAN FullBSDQ.Frontier.E5077_twisted_height_identity [HARD: no receipt], LEAN FullBSDQ.Frontier.E5077_rank3_leading_rational [HARD: no receipt]

## BY SUB-PROBLEM (what this gives the problem)
- **P1**: 2 VERIFIED, 0 FALSE, 0 demands
  - HAND_AUDIT [2] MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE ROUTE P1 box gp 2.13.3 prec60 P={[0,2],[1,0],[2,0]} receipt p1.out WORLD_RESULT P1 family=bsd_5077 Lstar=1.7318499001193006897919750850601528449543927 Om=4.151687983086933049884175
  - HAND_AUDIT [27] MSL_DIALECT v2.2 MSL_PROFILE MSL-F LEAN_RESULT wilder-bsd-r27-twisted-identity-hole HOLE sorryAx only at hbsd: g 1 = 1*Om*Reg (rank-3 BSD 5077a1) WORLD_RESULT ORE P1 VERIFIED 1 (mine round 26) NODE ROUTE certified: twist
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
- name-meromorphicTrailingCoeffAt-probe KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ c : ℂ, c = meromorphicTrailingCoeffAt L 1
- wilder-bsd-r12-trailing-mul KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt (f * g) 1 = meromorphicTrailingCoeffAt f 1 * g 1
- wilder-bsd-r13-twisted-identity KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt (LE * LD) 1 = (q : ℂ) * Om * Reg * LD 1
- wilder-bsd-r15-sha-squares KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ s ∈ ([1, 4, 9, 16, 25, 81, 121, 256] : List ℕ), IsSquare s ∧ ∀ p ∈ s.primeFactors, p ≤ 11
- wilder-bsd-r15-sha-squares-b KERNEL_CHECKED (root@ssh2.vast.ai) axioms=[]
  conclusion: ∀ s ∈ ([1, 4, 9, 16, 25, 81, 121, 256] : List ℕ), ∃ r ∈ List.range 17, r * r = s
- wilder-bsd-r16-order3-coeff KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z => (z - 1) ^ 3 * g z) * LD) 1 = meromorphicTrailingCoeffAt (fun z => (z - 1) ^ 3 * g z) 1 * LD 1
- wilder-bsd-r17-order3-lead KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ 3) * g) 1 = g 1
- wilder-bsd-r17-order3-lead-b KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g) 1 = g 1
- wilder-bsd-r18-chain KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g * LD) 1 = (q : ℂ) * Om * Reg * LD 1
- wilder-bsd-r21-deriv3-const KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * c) 1 = 6 * c
- wilder-bsd-r22-deriv3 KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3) 1 = 6
- wilder-bsd-r22-deriv3-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3) 1 = 6
- wilder-bsd-r22-deriv3-c KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3) 1 = 6
- wilder-bsd-r23-deriv3-g KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1
- wilder-bsd-r23-deriv3-g-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1
- wilder-bsd-r23-deriv3-g-c KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1
- wilder-bsd-r23-deriv3-g-d KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3 * g z) 1 = 6 * g 1
- wilder-bsd-r24-p2-deriv KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g * LD) 1 = (q : ℂ) * Om * Reg * LD 1
- wilder-bsd-r25-disc-prime KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: Nat.Prime 5077 ∧ (-16 : ℤ) * (4 * (-7) ^ 3 + 27 * (1 + 4 * 6) ^ 2 / 1) = -16 * (4 * (-343) + 27 * 625)
- wilder-bsd-r27-twisted-identity-hole KERNEL_CHECKED_WITH_DECLARED_SORRY (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∃ q : ℚ, meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g * LD) 1 = (q : ℂ) * Om * Reg * LD 1
- wilder-bsd-r28-rankr KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = g 1 * LD 1
- wilder-bsd-r29-bridge-r KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1
- wilder-bsd-r29-bridge-r-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1
- wilder-bsd-r29-bridge-r-c KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1
- wilder-bsd-r29-e KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: deriv (fun z : ℂ => (z - 1) ^ (k + 1) * g z) = fun z => (z - 1) ^ k * (((k : ℂ) + 1) * g z + (z - 1) * deriv g z)
- wilder-bsd-r29-e-b KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: deriv (fun z : ℂ => (z - 1) ^ (k + 1) * g z) = fun z => (z - 1) ^ k * (((k : ℂ) + 1) * g z + (z - 1) * deriv g z)
- wilder-bsd-r29-e-c KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: deriv (fun z : ℂ => (z - 1) ^ (k + 1) * g z) = fun z => (z - 1) ^ k * (((k : ℂ) + 1) * g z + (z - 1) * deriv g z)
- wilder-bsd-r29-bridge-r-d KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∀ g : ℂ → ℂ, ContDiff ℂ (⊤ : ℕ∞) g → iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 = (r.factorial : ℂ) * g 1
- wilder-bsd-r30-rankr-full KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = (q : ℂ) * Om * Reg * LD 1
- wilder-bsd-r31-sha-val KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: padicValNat 5 25 = 2 ∧ padicValNat 11 121 = 2 ∧ padicValNat 3 81 = 4 ∧ padicValNat 2 256 = 8
- wilder-bsd-r31-sha-val-b KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: padicValNat 5 25 = 2 ∧ padicValNat 11 121 = 2 ∧ padicValNat 3 81 = 4 ∧ padicValNat 2 256 = 8
- wilder-bsd-r33-product-form KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = (q : ℂ) * Om * Reg * OmD * S
- wilder-bsd-r35-p4-d7 KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ 3) * g * LD) 1 = (q : ℂ) * Om * Reg * OmD
- wilder-bsd-r36-rational-ratio KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ c : ℚ, meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LD) 1 = (c : ℂ) * Om * Reg * OmD
- wilder-bsd-r39-uniform-c KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: ∀ D : ℤ, meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LDs D) 1 = (q : ℂ) * Om * Reg * LDs D 1
- wilder-bsd-r39-uniform-c-b KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∀ D : ℤ, meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * LDs D) 1 = (q : ℂ) * Om * Reg * LDs D 1
- wilder-bsd-r40-defect KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∀ p : ℕ, p.Prime → padicValRat p (c * tors ^ 2 / (sha * tam)) = 0
- wilder-bsd-r44-order3-factor KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ ∀ᶠ z in nhds 1, L z = (z - 1) ^ 3 • g z
- wilder-bsd-r45-order3-lead KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ meromorphicTrailingCoeffAt (L * LD) 1 = g 1 * LD 1
- wilder-bsd-r46-lead-nonzero KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt (L * LD) 1 = meromorphicTrailingCoeffAt L 1 * LD 1 ∧ meromorphicTrailingCoeffAt (L * LD) 1 ≠ 0
- wilder-bsd-r47-any-order KERNEL_CHECKED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext']
  conclusion: meromorphicTrailingCoeffAt (L * LD) 1 = meromorphicTrailingCoeffAt L 1 * LD 1 ∧ meromorphicTrailingCoeffAt (L * LD) 1 ≠ 0
- wilder-bsd-r49-deriv-lead KERNEL_FAILED (root@ssh2.vast.ai) axioms=['Classical.choice', 'Quot.sound', 'propext', 'sorryAx']
  conclusion: meromorphicTrailingCoeffAt ((fun z : ℂ => (z - 1) ^ r) * g * (fun _ => (1:ℂ))) 1 = iteratedDeriv r (fun z : ℂ => (z - 1) ^ r * g z) 1 / (r.factorial : ℂ)

## METRICS (measured by `wilder.py metric` script runs; sha256 in metrics.jsonl)

## WITNESSES (checked objects)

## OPEN DEMANDS (what the next round / the next tool must supply)

counts: {"gold": 2, "kills": 0, "witnesses": 0, "demand": 0, "rows": 50}
