
/- /solve#3 step 15 (/jspace): NORMALIZED FACTORIZATION IS UNIQUE across coprime norms - the injective half of
   hc multiplicativity: u v = u' v' with u,u' ∈ gaussS m, v,v' ∈ gaussS n, gcd(m,n)=1 ⇒ u = u', v = v'. -/
lemma gauss_ne_zero_of_normd {z : GaussianInt} (hz : NormdG z) : z ≠ 0 := by
  rintro rfl
  unfold NormdG Normd at hz
  simp at hz

theorem mul_injective_normd {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : GaussianInt}
    (hu : u ∈ gaussS m) (hu' : u' ∈ gaussS m) (hv : v ∈ gaussS n) (hv' : v' ∈ gaussS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := gaussS_spec hu
  obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
  obtain ⟨Nv', -⟩ := gaussS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := dvd_of_dvd_mul_coprime_norm ⟨v, h.symm⟩ hcop
  have hu0 : u ≠ 0 := gauss_ne_zero_of_normd Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := normdG_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

#print axioms mul_injective_normd
