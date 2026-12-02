import FormalConjectures.Millennium.BSD
import Mathlib
/-! Honest analytic continuation ingredient: cusp-form coefficient matching on Re(s)>2. -/
namespace GPT62ModularBridge
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem matching_coefficients_give_Lseries (f : F) (a : ℕ → ℂ)
    (hz : a 0 = 0)
    (ha : ∀ n, a n =
       (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries a s =
      (Γ.strictWidthInfty : ℂ)^(-s) *
        ModularForm.L (by norm_num : (0 : ℤ) < 2) f s := by
  rw [LSeries_def₀ hz]
  have h := CuspForm.hasSum_L
    (hk := show (0 : ℤ) < 2 by norm_num) f
    (show (2 : ℝ) / 2 + 1 < s.re by norm_num; exact hs)
  have he := h.tsum_eq
  simpa only [ha] using he

#print axioms matching_coefficients_give_Lseries
end GPT62ModularBridge

/-! Strengthen a Dirichlet-series identity on Re(s)>2 to Re(s)>3/2 by analytic continuation. -/
namespace GPT62HalfplaneBridge
open Complex Filter
open scoped Topology

theorem identity_from_right_halfplane
    (a : ℕ → ℂ) (F : ℂ → ℂ)
    (habs : LSeries.abscissaOfAbsConv a ≤ ((3/2 : ℝ) : EReal))
    (hF : Differentiable ℂ F)
    (h2 : ∀ z : ℂ, 2 < z.re → LSeries a z = F z) :
    ∀ z : ℂ, 3/2 < z.re → LSeries a z = F z := by
  let U : Set ℂ := {z | (3/2 : ℝ) < z.re}
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (3/2 : ℝ)).isPreconnected
  have ha : AnalyticOnNhd ℂ (LSeries a) U := by
    intro z hz
    have hr : (3/2 : ℝ) < z.re := hz
    have hrE : ((3/2 : ℝ) : EReal) < (z.re : EReal) :=
      by exact_mod_cast hr
    exact (LSeries_analyticOnNhd a) z (lt_of_le_of_lt habs hrE)
  have hfan : AnalyticOnNhd ℂ F U := fun z hz => hF.analyticAt z
  have h0 : (3:ℂ) ∈ U := by norm_num [U]
  have hev : LSeries a =ᶠ[𝓝 (3:ℂ)] F :=
    Filter.eventually_of_mem ((Complex.isOpen_re_gt (2:ℝ)).mem_nhds (by norm_num))
      (fun z hz => h2 z hz)
  have heq : Set.EqOn (LSeries a) F U :=
    ha.eqOn_of_preconnected_of_eventuallyEq hfan hpre h0 hev
  exact fun z hz => heq hz

#print axioms identity_from_right_halfplane
end GPT62HalfplaneBridge

/-! Global holomorphy of the uncompleted cusp form L-series with width factor. -/
namespace GPT62ModularAnalyticProbe
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem uncompleted_modular_L_entire (f : F) :
    Differentiable ℂ (fun s : ℂ =>
      (Γ.strictWidthInfty : ℂ)^(-s) *
        ModularForm.L (by norm_num : (0 : ℤ) < 2) f s) := by
  have hw : (Γ.strictWidthInfty : ℂ) ≠ 0 := by
    exact_mod_cast Γ.strictWidthInfty_pos.ne'
  have hc : Differentiable ℂ
      (fun s : ℂ => (Γ.strictWidthInfty : ℂ)^(-s)) := by
    exact (differentiable_id.neg).const_cpow (Or.inl hw)
  exact hc.mul (CuspForm.differentiable_L
    (by norm_num : (0 : ℤ) < 2) f)
#print axioms uncompleted_modular_L_entire
end GPT62ModularAnalyticProbe

namespace GPT62ModularityFull
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem elliptic_continuation_of_full_coeff_match
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (hz : (((↑) ∘ E.LFunction) : ℕ → ℂ) 0 = 0)
    (ha : ∀ n : ℕ, (((↑) ∘ E.LFunction) : ℕ → ℂ) n =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (habs : LSeries.abscissaOfAbsConv (((↑) ∘ E.LFunction) : ℕ → ℂ)
      ≤ ((3/2 : ℝ) : EReal)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  let L : ℂ → ℂ := fun z =>
      (Γ.strictWidthInfty : ℂ)^(-z) *
        ModularForm.L (by norm_num : (0 : ℤ) < 2) f z
  have hd : Differentiable ℂ L :=
    GPT62ModularAnalyticProbe.uncompleted_modular_L_entire f
  have htwo : ∀ z : ℂ, 2 < z.re → LSeries a z = L z := by
    intro z hz2
    exact GPT62ModularBridge.matching_coefficients_give_Lseries f a hz ha z hz2
  have hall := GPT62HalfplaneBridge.identity_from_right_halfplane
    a L habs hd htwo
  refine ⟨L, ?_⟩
  constructor
  · intro z
    exact hd.analyticAt z
  · intro z hz
    change L z = LSeries a z
    exact (hall z hz).symm

#print axioms elliptic_continuation_of_full_coeff_match
end GPT62ModularityFull
