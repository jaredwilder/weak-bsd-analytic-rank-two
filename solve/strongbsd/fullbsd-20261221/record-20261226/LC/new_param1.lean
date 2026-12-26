/-- LC26: A PERIOD OF ℘ LIES IN THE LATTICE. If ℘(z + w) = ℘(z) at points z ≠ 0 arbitrarily close to 0, then w is
a lattice point: z²℘(z) → 1 at the pole, while z²℘(z + w) → 0 when ℘ is analytic at w. -/
theorem period_of_frequently (L : PeriodPair) (w : ℂ)
    (h : Filter.Frequently (fun z : ℂ => L.weierstrassP (z + w) = L.weierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ)) :
    w ∈ L.lattice := by
  by_contra hw
  have hA : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := PeriodPair.analyticAt_weierstrassPExcept _ 0
  have hB : AnalyticAt ℂ L.weierstrassP w := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_X hw
  have hp : Filter.Tendsto (fun z : ℂ => z ^ 2) (nhds 0) (nhds ((0 : ℂ) ^ 2)) := (continuous_pow 2).tendsto 0
  have hE : Filter.Tendsto (L.weierstrassPExcept 0) (nhds 0) (nhds (L.weierstrassPExcept 0 0)) :=
    hA.continuousAt.tendsto
  have h1 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 1) := by
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1) (nhds 0)
        (nhds ((0 : ℂ) ^ 2 * L.weierstrassPExcept 0 0 + 1)) := (hp.mul hE).add_const 1
    have e : (0 : ℂ) ^ 2 * L.weierstrassPExcept 0 0 + 1 = 1 := by simp
    rw [e] at ht0
    refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_X, mul_add, mul_one_div,
      div_self (pow_ne_zero 2 hz')]
  have h2 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP (z + w)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
    have hadd : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds w) := by
      have h0 : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds (0 + w)) :=
        (continuous_id.add continuous_const).tendsto 0
      rw [zero_add] at h0
      exact h0
    have hcw : Filter.Tendsto (fun z : ℂ => L.weierstrassP (z + w)) (nhds 0) (nhds (L.weierstrassP w)) :=
      hB.continuousAt.tendsto.comp hadd
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP (z + w)) (nhds 0)
        (nhds ((0 : ℂ) ^ 2 * L.weierstrassP w)) := hp.mul hcw
    have e : (0 : ℂ) ^ 2 * L.weierstrassP w = 0 := by simp
    rw [e] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z - z ^ 2 * L.weierstrassP (z + w))
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (1 - 0)) := h1.sub h2
  have h4 : Filter.Eventually (fun z : ℂ => z ^ 2 * L.weierstrassP z - z ^ 2 * L.weierstrassP (z + w) ≠ 0)
      (nhdsWithin (0 : ℂ) {0}ᶜ) := h3.eventually_ne (by norm_num)
  exact h (h4.mono (fun z hz heq => hz (by rw [heq, sub_self])))

/-- LC26: the same along any family tending to the origin (for instance toward a cusp). -/
theorem period_of_cusp {α : Type*} (l : Filter α) (L : PeriodPair) (w : ℂ) (Φ : α → ℂ)
    (hΦ : Filter.Tendsto Φ l (nhds 0))
    (h : Filter.Frequently (fun t => Φ t ≠ 0 ∧ L.weierstrassP (Φ t + w) = L.weierstrassP (Φ t)) l) :
    w ∈ L.lattice := by
  apply period_of_frequently L w
  rw [frequently_nhdsWithin_iff]
  exact hΦ.frequently (p := fun z : ℂ => L.weierstrassP (z + w) = L.weierstrassP z ∧ z ∈ ({0}ᶜ : Set ℂ))
    (h.mono (fun t ht => ⟨ht.2, Set.mem_compl_singleton_iff.mpr ht.1⟩))

/-- LC26: CUSP FORM OF THE LATTICE COMPARISON. F tends to 0 along l (a primitive vanishing at the cusp), G = F + s
(the move law of the primitive under a loop with symbol s), and the x-coordinate ℘(c·F) takes the same value
at G as at F at points with F ≠ 0 arbitrarily far along l. Then c·s is a lattice point. -/
theorem lattice_of_cusp_invariance {α : Type*} (l : Filter α) (L : PeriodPair) (s c : ℂ) (hc : c ≠ 0)
    (F G : α → ℂ) (hF : Filter.Tendsto F l (nhds 0)) (hG : ∀ t, G t = F t + s)
    (h : Filter.Frequently (fun t => F t ≠ 0 ∧ L.weierstrassP (c * G t) = L.weierstrassP (c * F t)) l) :
    c * s ∈ L.lattice := by
  apply period_of_cusp l L (c * s) (fun t => c * F t)
  · have h0 : Filter.Tendsto (fun t => c * F t) l (nhds (c * 0)) := hF.const_mul c
    rw [mul_zero] at h0
    exact h0
  · refine h.mono (fun t ht => ⟨mul_ne_zero hc ht.1, ?_⟩)
    show L.weierstrassP (c * F t + c * s) = L.weierstrassP (c * F t)
    rw [← mul_add, ← hG t]
    exact ht.2

/-- LC26: POINT FORM OF THE LATTICE COMPARISON. If the points of the curve with parameters z and z + w coincide
(same ℘ and same ℘', both parameters off the lattice), then w is a lattice point. -/
theorem lattice_of_point_pair (L : PeriodPair) (z w : ℂ) (hz : z ∉ L.lattice) (hzw : z + w ∉ L.lattice)
    (e : L.weierstrassP (z + w) = L.weierstrassP z)
    (d : L.derivWeierstrassP (z + w) = L.derivWeierstrassP z) : w ∈ L.lattice := by
  have h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.cubic_inj hzw hz e d
  rwa [add_sub_cancel_left] at h
