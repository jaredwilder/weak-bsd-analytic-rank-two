import Mathlib

/-!
# Fricke chain: exact vertical boundary values by algebra (/solve#2 step 3, jspace idea 3, Claude Opus 5.5)

For any Möbius map M z = (a z + b)/(c z + d) (complex entries, det D ≠ 0) that keeps ℍ inside ℍ, if f
obeys f(Mz)·D/(cz+d)² = ε·f(z), then F∘M = ε·F + C for a primitive F of f. If, in addition, M carries the
vertical ray above x0 onto the vertical ray above r (M(x0 + i·λ/t) = r + i·t) and F(x0 + iY) → L as Y → ∞,
then the vertical boundary value at r EXISTS and equals ε·L + C.

For E41: r = a/41 = γ_a(0) with γ_a ∈ Γ0(32), and M = γ_a·W32 with f32|W32 = −f32.
So B(a/41) = C_a − 0, and B is pinned to the period constants. That is the cusp law the Farey link needs.
-/

open Complex Filter Topology Set

namespace FrickeChain

theorem mob_hasDeriv (a b c d : ℂ) (z : ℂ) (hden : c * z + d ≠ 0) :
    HasDerivAt (fun w : ℂ => (a * w + b) / (c * w + d)) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have h2 : HasDerivAt (fun w : ℂ => c * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  have h := h1.div h2 hden
  have e : (a * d - b * c) / (c * z + d) ^ 2 = (a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2 := by
    congr 1; ring
  rw [e]; exact h

/-- **F∘M = ε·F + C** on ℍ, for any Möbius M preserving ℍ with the twisted weight-2 law. -/
theorem mobius_const (f F : ℂ → ℂ) (a b c d ε : ℂ)
    (hden : ∀ z : ℂ, 0 < z.im → c * z + d ≠ 0)
    (hmap : ∀ z : ℂ, 0 < z.im → 0 < ((a * z + b) / (c * z + d)).im)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hlaw : ∀ z : ℂ, 0 < z.im →
      f ((a * z + b) / (c * z + d)) * ((a * d - b * c) / (c * z + d) ^ 2) = ε * f z) :
    ∃ C : ℂ, ∀ z : ℂ, 0 < z.im → F ((a * z + b) / (c * z + d)) = ε * F z + C := by
  set S : Set ℂ := {z : ℂ | 0 < z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  set g : ℂ → ℂ := fun w => F ((a * w + b) / (c * w + d)) - ε * F w with hg
  have hgd : ∀ z ∈ S, HasDerivAt g 0 z := by
    intro z hz
    have hm := mob_hasDeriv a b c d z (hden z hz)
    have hFM := (hF _ (hmap z hz)).comp z hm
    have h := hFM.sub ((hF z hz).const_mul ε)
    rw [hlaw z hz, sub_self] at h
    exact h
  have hdiff : DifferentiableOn ℂ g S := fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
  have hderiv : S.EqOn (deriv g) 0 := fun z hz => (hgd z hz).deriv
  have hI : (I : ℂ) ∈ S := by show 0 < I.im; simp
  refine ⟨g I, fun z hz => ?_⟩
  have := hSo.is_const_of_deriv_eq_zero hSc hdiff hderiv hz hI
  simp only [hg] at this ⊢
  linear_combination this

/-- **Vertical boundary value by the chain**: M maps the ray above x0 onto the ray above r. -/
theorem vertical_value (f F : ℂ → ℂ) (a b c d ε : ℂ)
    (hden : ∀ z : ℂ, 0 < z.im → c * z + d ≠ 0)
    (hmap : ∀ z : ℂ, 0 < z.im → 0 < ((a * z + b) / (c * z + d)).im)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hlaw : ∀ z : ℂ, 0 < z.im →
      f ((a * z + b) / (c * z + d)) * ((a * d - b * c) / (c * z + d) ^ 2) = ε * f z)
    (x0 r lam : ℝ) (hlam : 0 < lam) (L : ℂ)
    (hray : ∀ t : ℝ, 0 < t → (a * ((x0 : ℂ) + I * ((lam / t : ℝ) : ℂ)) + b) /
        (c * ((x0 : ℂ) + I * ((lam / t : ℝ) : ℂ)) + d) = (r : ℂ) + I * t)
    (hinf : Tendsto (fun Y : ℝ => F ((x0 : ℂ) + I * Y)) atTop (𝓝 L)) :
    ∃ C : ℂ, Tendsto (fun t : ℝ => F ((r : ℂ) + I * t)) (𝓝[>] 0) (𝓝 (ε * L + C)) := by
  obtain ⟨C, hC⟩ := mobius_const f F a b c d ε hden hmap hF hlaw
  refine ⟨C, ?_⟩
  have hY : Tendsto (fun t : ℝ => lam / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hlam
  have hcomp := (hinf.comp hY)
  have hmain : Tendsto (fun t : ℝ => ε * F ((x0 : ℂ) + I * ((lam / t : ℝ) : ℂ)) + C) (𝓝[>] 0)
      (𝓝 (ε * L + C)) := (hcomp.const_mul ε).add_const C
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hz : 0 < ((x0 : ℂ) + I * ((lam / t : ℝ) : ℂ)).im := by
    simp; exact div_pos hlam ht'
  rw [← hray t ht', hC _ hz]

end FrickeChain

#print axioms FrickeChain.mobius_const
#print axioms FrickeChain.vertical_value
