import Mathlib

/-!
The BSD limit in its classical form (12-22, for `Q2a_limit_at_one` in fullBSD_Q).
For an entire `L` with a zero of exact order `r` at `1`, the trailing coefficient at `1` is
`L^{(r)}(1) / r!`, so the frozen limit `(s-1)^(-r) L(s) → c` is the literature's
`L^{(r)}(E,1)/r! = c`.
-/

open Filter Topology

theorem trailing_eq_iteratedDeriv (L : ℂ → ℂ) (hL : Differentiable ℂ L) (r : ℕ)
    (hord : meromorphicOrderAt L 1 = r) :
    meromorphicTrailingCoeffAt L 1 = iteratedDeriv r L 1 / (r.factorial : ℂ) := by
  classical
  have ha : AnalyticAt ℂ L 1 := hL.analyticAt 1
  have hord' : analyticOrderAt L 1 = r := by
    have h := ha.meromorphicOrderAt_eq
    rw [hord] at h
    cases hn : analyticOrderAt L 1 with
    | top => rw [hn] at h; simp at h
    | coe m =>
      rw [hn] at h
      have hm : ((r : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) := by simpa using h
      have hrm : (r : ℤ) = m := WithTop.coe_injective hm
      have : m = r := by exact_mod_cast hrm.symm
      rw [this]
  obtain ⟨g, hg, hg0, hfg⟩ := ha.analyticOrderAt_eq_natCast.mp hord'
  have htrail : meromorphicTrailingCoeffAt L 1 = g 1 := by
    apply hg.meromorphicTrailingCoeffAt_of_eq_nhdsNE
    rw [hord]
    filter_upwards [nhdsWithin_le_nhds hfg] with z hz
    rw [hz]
    simp [zpow_natCast]
  set R₁ : ℂ → ℂ := fun z => if z = 1 then g 1 else L z / (z - 1) ^ r with hR₁
  have hloc : ∀ᶠ z in 𝓝 (1 : ℂ), R₁ z = g z := by
    filter_upwards [hfg] with z hz
    by_cases h1 : z = 1
    · subst h1; simp [hR₁]
    · have hne : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      simp only [hR₁, if_neg h1, hz, smul_eq_mul]
      field_simp
  have hR₁an : ∀ z, AnalyticAt ℂ R₁ z := by
    intro z
    by_cases h1 : z = 1
    · subst h1
      exact hg.congr (hloc.mono fun w hw => hw.symm)
    · have hev : (fun w => L w / (w - 1) ^ r) =ᶠ[𝓝 z] R₁ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
        have hw' : w ≠ 1 := hw
        simp [hR₁, if_neg hw']
      have hpow : AnalyticAt ℂ (fun w : ℂ => (w - 1) ^ r) z := by fun_prop
      have hz : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      exact ((hL.analyticAt z).div hpow hz).congr hev
  have hfac : ∀ z, L z = (z - 1) ^ (r + 0) * R₁ z := by
    intro z
    by_cases h1 : z = 1
    · subst h1
      have h0 := hfg.self_of_nhds
      rw [h0]
      simp [hR₁, smul_eq_mul]
    · have hne : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      simp only [hR₁, if_neg h1, add_zero]
      field_simp
  obtain ⟨R₂, -, hR₂⟩ :=
    iteratedDeriv_mul_pow_sub_of_analytic (k := r) (t := 0) (z₀ := (1 : ℂ)) hR₁an hfac
  have hd := hR₂ 1
  simp only [sub_self, pow_zero, one_mul, zero_mul, add_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hd
  have hR1 : R₁ 1 = g 1 := by simp [hR₁]
  have hfact : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [htrail, hd, hR1]
  field_simp

/-- The frozen BSD limit is the classical derivative statement. -/
theorem bsd_limit_iff_derivative (L : ℂ → ℂ) (hL : Differentiable ℂ L) (r : ℕ)
    (hord : meromorphicOrderAt L 1 = r) (c : ℂ) :
    Tendsto ((fun x : ℂ => x - 1) ^ (-(meromorphicOrderAt L 1).untop₀) • L) (𝓝[≠] (1 : ℂ)) (𝓝 c) ↔
      iteratedDeriv r L 1 / (r.factorial : ℂ) = c := by
  have hT := (hL.analyticAt 1).meromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [← trailing_eq_iteratedDeriv L hL r hord]
  exact ⟨fun h => tendsto_nhds_unique hT h, fun h => h ▸ hT⟩

#print axioms trailing_eq_iteratedDeriv
#print axioms bsd_limit_iff_derivative
