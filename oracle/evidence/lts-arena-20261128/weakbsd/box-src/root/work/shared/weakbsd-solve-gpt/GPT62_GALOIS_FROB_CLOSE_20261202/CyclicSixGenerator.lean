import CyclicSixFields
/-! A group of order six containing an element of order six has exactly
that element and its inverse as its two generators. -/
namespace GPT62GeneralFrob
open NumberField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000

theorem order_six_eq_or_inverse {G : Type*} [Group G] [Finite G]
    (g h : G) (hg : orderOf g = 6) (hG : Nat.card G = 6)
    (hh : orderOf h = 6) : h = g ∨ h = g⁻¹ := by
  have htop : Subgroup.zpowers g = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp
    simpa [Nat.card_zpowers, hg, hG]
  have hz : h ∈ Subgroup.zpowers g := by rw [htop]; simp
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff h g).mp
    (mem_powers_iff_mem_zpowers.mpr hz)
  have he : h = g ^ (n % 6) := by
    calc
      h = g ^ n := hn.symm
      _ = g ^ (n % orderOf g) := (pow_mod_orderOf g n).symm
      _ = g ^ (n % 6) := by rw [hg]
  have hor : orderOf (g ^ (n % 6)) = 6 := by rw [←he]; exact hh
  have hr : n % 6 = 1 ∨ n % 6 = 5 := by
    have hb : n % 6 < 6 := Nat.mod_lt n (by decide)
    interval_cases ht : n % 6 <;> simp [ht, orderOf_pow, hg] at hor ⊢
  rcases hr with h1 | h5
  · left
    simpa [h1] using he
  · right
    rw [he,h5]
    have hp : g ^ 6 = 1 := by simpa [hg] using pow_orderOf_eq_one g
    calc
      g ^ 5 = (g ^ 5 * g) * g⁻¹ := by simp
      _ = g ^ 6 * g⁻¹ := by rw [←pow_succ]
      _ = g⁻¹ := by rw [hp,one_mul]

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
include ho

theorem actual_relative_generator_or_inverse (σ : E ≃ₐ[K E g] E)
    (hσ : orderOf σ = 6) : σ = gen E g ∨ σ = (gen E g)⁻¹ := by
  apply order_six_eq_or_inverse (gen E g) σ (gen_order E g ho)
    (by rw [IsGalois.card_aut_eq_finrank,degree_six E g ho]) hσ

#print axioms order_six_eq_or_inverse
#print axioms actual_relative_generator_or_inverse
end
end GPT62GeneralFrob
