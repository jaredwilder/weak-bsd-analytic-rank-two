
/- /solve#3: THE FAMILY CLOSE, reduced in the kernel. Infinitely many primes n ≡ 5 mod 8 (Dirichlet, CLEAN);
for each, weak BSD for E_n follows from its ε = -1 self-dual pair with nonzero log-moment + rank 1. -/
def famS : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famS_infinite : famS.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

/-- The per-curve analytic + arithmetic input for E_n (the PAIR_n + rank_n gap, as data). -/
structure EnInput (n : ℕ) where
  P : WeakFEPair ℂ
  G : ℂ → ℂ
  hfg : P.g = P.f
  h0 : P.f₀ = 0
  hg : P.g₀ = 0
  hk : P.k = 2
  he : P.ε = -1
  hG : Differentiable ℂ G
  hG1 : G 1 ≠ 0
  hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (EnQ n).toAffine.LSeries s
  F : ℝ → ℝ
  hF : ∀ x, P.f x = (F x : ℂ)
  hT : ∫ t in Set.Ioi (0 : ℝ), Real.log t * F t ≠ 0
  hrank : Module.finrank ℤ (EnQ n).toAffine.Point = 1

/-- Weak BSD for any E_n from its input (real proof: order 1 from the log-moment, then rank-1 assembly). -/
theorem En_weakBSD_of_input (n : ℕ) (I : EnInput n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine := by
  have hord := selfdual_order_one_of_logint I.P I.hfg I.h0 I.hg I.hk I.he I.F I.hF I.hT
  exact weakBSD_of_order_one (EnQ n) I.P.Λ I.G (fun s => I.P.differentiableAt_Λ (Or.inr I.h0) (Or.inr I.hg)) I.hG I.hmatch hord I.hG1 I.hrank

/-- **THE FAMILY CLOSE**: given the per-n inputs, infinitely many congruent curves satisfy weak BSD. -/
theorem family_weakBSD_of_inputs (inp : ∀ n ∈ famS, EnInput n) :
    famS.Infinite ∧ ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  ⟨famS_infinite, fun n hn => En_weakBSD_of_input n (inp n hn)⟩

#print axioms family_weakBSD_of_inputs
