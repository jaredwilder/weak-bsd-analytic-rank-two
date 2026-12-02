
/- /solve#4 step 11 (/impossible): THE SPLITTING - for coprime m, n every normalized w of norm mn is u·v with
   u ∈ gaussS m, v ∈ gaussS n. Strong induction on m, peeling z / z̄ (split p) or -p (inert p). -/
lemma normdG_norm_odd {w : GaussianInt} (hD : NormdG w) : Zsqrtd.norm w % 2 = 1 := by
  unfold NormdG Normd at hD
  have ho : Odd w.re := Int.odd_iff.mpr hD.1
  have he : Even w.im := Int.even_iff.mpr hD.2.1
  have : Odd (w.re * w.re + w.im * w.im) := (ho.mul ho).add_even (he.mul_right _)
  rw [Zsqrtd.norm_def]
  have h2 : w.re * w.re - -1 * w.im * w.im = w.re * w.re + w.im * w.im := by ring
  rw [h2]; exact Int.odd_iff.mp this

theorem gaussS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ gaussS (m * n),
    ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := gaussS_spec hw
  have hodd := normdG_norm_odd Dw
  rw [Nw] at hodd
  have peel : ∀ (q : ℕ) (π w' : GaussianInt), π ∈ gaussS q → q ∣ m → 1 < q → w = π * w' → NormdG w' →
      ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := gaussS_spec hπ
    obtain ⟨m', rfl⟩ := hqm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hodd
    have hm'lt : m' < q * m' := by
      have : 0 < m' := Nat.pos_of_ne_zero hm'0
      nlinarith
    have Nw' : Zsqrtd.norm w' = ((m' * n : ℕ) : ℤ) := by
      have h := congrArg Zsqrtd.norm hwe
      rw [Zsqrtd.norm_mul, Nπ, Nw] at h
      push_cast at h ⊢
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply mul_left_cancel₀ hq0
      linear_combination -h
    obtain ⟨u', hu', v, hv, rfl⟩ :=
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_gaussS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
    refine ⟨π * u', mem_gaussS_of ?_ (normdG_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_gaussS_of (by simp) normdG_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := h2 ▸ hpm
      have h3 : (m * n) % 2 = 1 := by omega
      have he : Even (m * n) := (even_iff_two_dvd.mpr h2m).mul_right n
      rw [Nat.even_iff] at he
      omega
    have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
      obtain ⟨Nz, Dz⟩ := gaussS_spec hz
      have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
      have hzp : z ∣ (p : GaussianInt) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]; norm_cast⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]; push_cast
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hzp _) _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (normdG_div Dz (hv ▸ Dw))
      · have Dv : NormdG v := normdG_div Dz (hv ▸ normdG_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_gaussS hz) hpm hp.one_lt hw' (normdG_star Dv)
    · haveI := Fact.mk hp
      have hsq : w.re ^ 2 + w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, Zsqrtd.norm_def]; ring
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd h3 hdvd
      set w0 : GaussianInt := ⟨-a, -b⟩ with hw0
      set π : GaussianInt := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NormdG π := by
        unfold NormdG Normd; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_gaussS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (normdG_div Dπ (hwe ▸ Dw))

#print axioms gaussS_split
