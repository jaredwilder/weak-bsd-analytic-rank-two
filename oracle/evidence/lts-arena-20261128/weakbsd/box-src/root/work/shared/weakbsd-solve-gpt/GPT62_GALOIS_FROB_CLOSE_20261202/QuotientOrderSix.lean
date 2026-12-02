import KummerSixthKernel
namespace GPT62GeneralFrob
open NumberField
noncomputable section
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

theorem order_six_in_finite_affine_quotient (g:G)
  (h6:g^6∈N) (h2:g^2∉N) (h3:g^3∉N) :
  orderOf (QuotientGroup.mk' N g) = 6 := by
  let x := QuotientGroup.mk' N g
  have hp (k:ℕ) : x^k=1 ↔ g^k∈N := by
    change ((QuotientGroup.mk' N) g)^k=1 ↔ _
    rw [QuotientGroup.mk'_apply, ←QuotientGroup.mk_pow N g k, QuotientGroup.eq_one_iff]
  have he6 : x^6=1 := (hp 6).mpr h6
  have he2 : x^2≠1 := fun hh => h2 ((hp 2).mp hh)
  have he3 : x^3≠1 := fun hh => h3 ((hp 3).mp hh)
  have hdvd : orderOf x ∣ 6 := (orderOf_dvd_iff_pow_eq_one).mpr he6
  have hd2 : ¬orderOf x ∣ 2 := fun hh => he2 ((orderOf_dvd_iff_pow_eq_one).mp hh)
  have hd3 : ¬orderOf x ∣ 3 := fun hh => he3 ((orderOf_dvd_iff_pow_eq_one).mp hh)
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by decide : 0 < 6) hdvd
  have hnz : orderOf x ≠ 0 := by
    intro hz
    rw [hz] at hdvd
    norm_num at hdvd
  have hlo : 1 ≤ orderOf x := by omega
  interval_cases hor : orderOf x <;> simp [hor] at hdvd hd2 hd3 ⊢

#print axioms order_six_in_finite_affine_quotient
end
end GPT62GeneralFrob
