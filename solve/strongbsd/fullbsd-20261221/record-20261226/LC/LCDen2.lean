import Mathlib

/-! LCDen2 (615217b5, cowboy ride volley 1): THE IMAGE IS CYCLIC.
A homomorphism from a group to the reals whose values all lie in (1/D)·ℤ·a has cyclic image: ONE real number ω, a
rational multiple of `a`, attained as a value, with every value an INTEGER multiple of ω.
Use: the real parts of the Γ0(N) loop symbols of a curve's newform. ω is the real period of the modular lattice, and
the common denominator D of LCDen1 disappears: every loop symbol's real part is an integer multiple of ω. -/

namespace FullBSDQ.LCDen

/-- Values in (1/D)·ℤ·a  ⟹  the image is ℤ·ω for one attained ω = q·a, q rational. -/
theorem cyclic_of_common_den {G : Type*} [Group G] (φ : G →* Multiplicative ℝ) (a : ℝ)
    (D : ℕ) (hD : D ≠ 0) (h : ∀ g : G, ∃ n : ℤ, (D : ℝ) * Multiplicative.toAdd (φ g) = (n : ℝ) * a) :
    ∃ ω : ℝ, (∃ q : ℚ, ω = (q : ℝ) * a) ∧
      (∀ g : G, ∃ n : ℤ, Multiplicative.toAdd (φ g) = (n : ℝ) * ω) ∧
      ∃ g : G, Multiplicative.toAdd (φ g) = ω := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  let K : AddSubgroup ℤ :=
    { carrier := {n | ∃ g : G, (D : ℝ) * Multiplicative.toAdd (φ g) = (n : ℝ) * a}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro n m ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g * g', ?_⟩
        rw [map_mul, toAdd_mul]
        push_cast
        linear_combination hg + hg'
      neg_mem' := by
        rintro n ⟨g, hg⟩
        refine ⟨g⁻¹, ?_⟩
        rw [map_inv, toAdd_inv]
        push_cast
        linear_combination -hg }
  have hmem : ∀ n : ℤ, n ∈ K ↔ ∃ g : G, (D : ℝ) * Multiplicative.toAdd (φ g) = (n : ℝ) * a :=
    fun n => Iff.rfl
  obtain ⟨k, hk⟩ := Int.subgroup_cyclic K
  have hkK : k ∈ K := by
    rw [hk]
    exact AddSubgroup.subset_closure (Set.mem_singleton k)
  refine ⟨(k : ℝ) * a / D, ⟨(k : ℚ) / D, by push_cast; ring⟩, fun g => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := h g
    have hnK : n ∈ K := (hmem n).mpr ⟨g, hn⟩
    rw [hk, AddSubgroup.mem_closure_singleton] at hnK
    obtain ⟨m, hm⟩ := hnK
    have hmn : (n : ℝ) = (m : ℝ) * (k : ℝ) := by rw [← hm, smul_eq_mul, Int.cast_mul]
    rw [hmn] at hn
    refine ⟨m, ?_⟩
    rw [mul_div_assoc', eq_div_iff hD']
    linear_combination hn
  · obtain ⟨g, hg⟩ := (hmem k).mp hkK
    refine ⟨g, ?_⟩
    rw [eq_div_iff hD']
    linear_combination hg

/-- The same with the generator normalized to be nonnegative. -/
theorem cyclic_of_common_den_nonneg {G : Type*} [Group G] (φ : G →* Multiplicative ℝ) (a : ℝ)
    (D : ℕ) (hD : D ≠ 0) (h : ∀ g : G, ∃ n : ℤ, (D : ℝ) * Multiplicative.toAdd (φ g) = (n : ℝ) * a) :
    ∃ ω : ℝ, 0 ≤ ω ∧ (∃ q : ℚ, ω = (q : ℝ) * a) ∧
      (∀ g : G, ∃ n : ℤ, Multiplicative.toAdd (φ g) = (n : ℝ) * ω) ∧
      ∃ g : G, Multiplicative.toAdd (φ g) = ω := by
  obtain ⟨ω, ⟨q, hq⟩, hall, g0, hg0⟩ := cyclic_of_common_den φ a D hD h
  rcases le_or_gt 0 ω with hω | hω
  · exact ⟨ω, hω, ⟨q, hq⟩, hall, g0, hg0⟩
  · refine ⟨-ω, by linarith, ⟨-q, by rw [hq]; push_cast; ring⟩, fun g => ?_, g0⁻¹, by rw [map_inv, toAdd_inv, hg0]⟩
    obtain ⟨n, hn⟩ := hall g
    exact ⟨-n, by rw [hn]; push_cast; ring⟩

/-- All the values vanish exactly when the generator is zero. -/
theorem cyclic_gen_eq_zero_iff {G : Type*} [Group G] (φ : G →* Multiplicative ℝ) (ω : ℝ)
    (hall : ∀ g : G, ∃ n : ℤ, Multiplicative.toAdd (φ g) = (n : ℝ) * ω)
    (hatt : ∃ g : G, Multiplicative.toAdd (φ g) = ω) :
    ω = 0 ↔ ∀ g : G, Multiplicative.toAdd (φ g) = 0 := by
  constructor
  · intro h0 g
    obtain ⟨n, hn⟩ := hall g
    rw [hn, h0, mul_zero]
  · intro h
    obtain ⟨g, hg⟩ := hatt
    rw [← hg, h g]

/-- If `m * s` is an integer then the denominator of `s` divides `m`. -/
theorem LC_den_dvd_of_mul_int (s : ℚ) (m n : ℤ) (h : (m : ℚ) * s = (n : ℚ)) : (s.den : ℤ) ∣ m := by
  by_cases hm : m = 0
  · rw [hm]
    exact dvd_zero _
  · have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hs : s = (n : ℚ) / (m : ℚ) := by
      rw [eq_div_iff hmQ, mul_comm]
      exact h
    rw [hs, ← Rat.divInt_eq_div]
    exact Rat.den_dvd n m

end FullBSDQ.LCDen

#print axioms FullBSDQ.LCDen.LC_den_dvd_of_mul_int
#print axioms FullBSDQ.LCDen.cyclic_of_common_den
#print axioms FullBSDQ.LCDen.cyclic_of_common_den_nonneg
#print axioms FullBSDQ.LCDen.cyclic_gen_eq_zero_iff
