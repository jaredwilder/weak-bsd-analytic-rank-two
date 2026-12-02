
/- /solve#3: THE FROZEN FAMILY TARGET. Infinitely many congruent curves E_n (n prime ≡ 5 mod 8) satisfy
weak BSD. Infinitude: PROVED (Dirichlet). Per-n weak BSD: the honest remaining gap = PAIR_n (ε = -1 FE,
order 1 via cert) + rank_n (2-descent); coefficients for these n are CLEAN (En_family_coeff_sqfree). -/
def famS : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famS_infinite : famS.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

theorem famS_coeff (n : ℕ) (hn : n ∈ famS) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χJ n m * E32Q.LFunction m := by
  obtain ⟨hp, h8⟩ := hn
  refine En_family_coeff_sqfree n (by omega) hp.squarefree ?_ m hm
  intro h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
  omega

/-- GAP (per n): weak BSD for E_n, n prime ≡ 5 mod 8. -/
theorem En_weakBSD_gap (n : ℕ) (hn : n ∈ famS) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine := by
  sorry

/-- **THE FAMILY CLOSE** (frozen): infinitely many E_n with weak BSD. OPEN only at En_weakBSD_gap. -/
theorem family_weakBSD : famS.Infinite ∧
    ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  ⟨famS_infinite, En_weakBSD_gap⟩

#print axioms famS_infinite
#print axioms famS_coeff
#print axioms family_weakBSD
