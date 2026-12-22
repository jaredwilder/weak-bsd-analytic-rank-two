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


/-!
The BSD limit's left side is real (12-22, for `Q2a_derivative_form` in fullBSD_Q).
An entire `L` with `conj (L (conj z)) = L z` (the proof's `heq`, from real Dirichlet coefficients)
has every iterated derivative real on the real axis; so `L^{(r)}(1)/r!` is a real number and the
frontier identity is an identity of reals.
-/

open ComplexConjugate

theorem deriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hsym : ∀ z, conj (f (conj z)) = f z) :
    ∀ z, conj (deriv f (conj z)) = deriv f z := by
  intro z
  have h1 : HasDerivAt (fun w => conj (f (conj w))) (conj (deriv f (conj z))) (conj (conj z)) :=
    (hf (conj z)).hasDerivAt.conj_conj
  rw [Complex.conj_conj] at h1
  have hfun : (fun w => conj (f (conj w))) = f := funext hsym
  rw [hfun] at h1
  exact h1.deriv.symm

theorem iteratedDeriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) :
    ∀ z, conj (iteratedDeriv n f (conj z)) = iteratedDeriv n f z := by
  have hcd : ContDiff ℂ ⊤ f := hf.contDiff
  induction n with
  | zero => simpa using hsym
  | succ n ih =>
    have hdn : Differentiable ℂ (iteratedDeriv n f) :=
      hcd.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    intro z
    rw [iteratedDeriv_succ]
    exact deriv_conj_symm hdn ih z

theorem iteratedDeriv_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n f x).im = 0 := by
  have h := iteratedDeriv_conj_symm hf hsym n x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h


/-- Real (integer) Dirichlet coefficients make an entire continuation conjugation-symmetric. -/
theorem conj_symm_of_LSeries {L : ℂ → ℂ} (hL : Differentiable ℂ L) (a : ℕ → ℤ)
    (hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) :
    ∀ z, conj (L (conj z)) = L z := by
  set M : ℂ → ℂ := fun s => conj (L (conj s)) with hMdef
  have hM : Differentiable ℂ M := fun z => by
    simpa [hMdef, Function.comp_def] using (hL (conj z)).conj_conj
  have hMagree : ∀ s : ℂ, 3 / 2 < s.re → M s = L s := by
    intro s hs
    have hs' : 3 / 2 < (conj s).re := by simpa using hs
    simp only [hMdef]
    rw [hagree _ hs', hagree _ hs, LSeries, LSeries, Complex.conj_tsum]
    congr 1
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · simp
    · have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
      rw [map_div₀, Complex.cpow_conj _ _ harg]
      simp [Complex.conj_conj, map_intCast]
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : M =ᶠ[nhds (2 : ℂ)] L :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds (by norm_num)) fun s hs => hMagree s hs
  have heq : Set.EqOn M L Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hM.analyticAt z)
      (fun z _ => hL.analyticAt z) isPreconnected_univ (Set.mem_univ 2) hev
  intro z
  simpa [hMdef] using heq (Set.mem_univ z)

/-- Both pieces together: every Taylor coefficient at 1 of an entire L-function with integer
coefficients is real. -/
theorem iteratedDeriv_real_of_LSeries {L : ℂ → ℂ} (hL : Differentiable ℂ L) (a : ℕ → ℤ)
    (hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) (n : ℕ) :
    iteratedDeriv n L 1 = ((iteratedDeriv n L 1).re : ℂ) := by
  have h := iteratedDeriv_real hL (conj_symm_of_LSeries hL a hagree) n 1
  rw [Complex.ofReal_one] at h
  exact Complex.ext (by simp) (by simp [h])


/-- The BSD limit's left side is a positive real: if `L` is entire, conjugation-symmetric,
positive on `(1, ∞)` and has a zero of exact order `r` at `1`, its trailing coefficient at `1`
is a positive real number. -/
theorem trailing_pos {L : ℂ → ℂ} (hL : Differentiable ℂ L) (r : ℕ)
    (hord : meromorphicOrderAt L 1 = r) (hsym : ∀ z, conj (L (conj z)) = L z)
    (hpos : ∀ σ : ℝ, 1 < σ → 0 < (L σ).re) :
    (meromorphicTrailingCoeffAt L 1).im = 0 ∧ 0 < (meromorphicTrailingCoeffAt L 1).re := by
  set c := meromorphicTrailingCoeffAt L 1 with hc
  have hcD : c = iteratedDeriv r L 1 / (r.factorial : ℂ) := trailing_eq_iteratedDeriv L hL r hord
  have hDim : (iteratedDeriv r L ((1 : ℝ) : ℂ)).im = 0 := iteratedDeriv_real hL hsym r 1
  rw [Complex.ofReal_one] at hDim
  have him : c.im = 0 := by
    rw [hcD, Complex.div_natCast_im, hDim, zero_div]
  have hne : c ≠ 0 := by
    apply (hL.analyticAt 1).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
    rw [hord]; simp
  have hT := (hL.analyticAt 1).meromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [hord] at hT
  have hmap : Filter.Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have h1 : σ ≠ 1 := ne_of_gt hσ
      simpa [Complex.ofReal_eq_one] using h1
  have hlim := ((Complex.continuous_re.tendsto c).comp (hT.comp hmap))
  have hnn : 0 ≤ c.re := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (0 : ℝ) < σ - 1 := sub_pos.mpr hσ
    have hval : ((fun x : ℂ => x - 1) ^ (-((r : WithTop ℤ).untop₀)) • L) (σ : ℂ) =
        (((σ - 1) ^ (-(r : ℤ)) : ℝ) : ℂ) * L σ := by
      simp [Pi.smul_apply, smul_eq_mul, Complex.ofReal_zpow]
    simp only [Function.comp_apply, hval, Complex.re_ofReal_mul]
    exact (mul_pos (zpow_pos hσ1 _) (hpos σ hσ)).le
  refine ⟨him, lt_of_le_of_ne hnn fun h0 => hne ?_⟩
  exact Complex.ext (by simpa using h0.symm) (by simpa using him)

#print axioms trailing_pos
