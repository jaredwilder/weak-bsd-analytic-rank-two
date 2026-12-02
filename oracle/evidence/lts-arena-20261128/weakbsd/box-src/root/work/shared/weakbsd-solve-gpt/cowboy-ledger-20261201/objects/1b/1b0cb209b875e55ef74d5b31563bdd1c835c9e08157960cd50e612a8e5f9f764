import FormalConjectures.Millennium.BSD
import Mathlib

/-!
A finite-order, root-number parity theorem for an entire
nonzero completed elliptic L-function. No BSD or Hasse--Weil
conjecture imported as a proof.
-/

namespace GPT6WeakBSD
open Complex

theorem finite_central_order_and_root_sign
    (F : ℂ → ℂ) (ε : ℂ)
    (hA : ∀ z, AnalyticAt ℂ F z)
    (hNonzero : ∃ z, F z ≠ 0)
    (hFE : ∀ s, F (2 - s) = ε * F s) :
    ∃ r : ℕ, analyticOrderAt F 1 = r ∧ ε = (-1 : ℂ)^r := by
  have hn : analyticOrderAt F 1 ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hA).mp ht
    rcases hNonzero with ⟨z, hz'⟩
    exact hz' (congrFun hz z)
  cases horder : analyticOrderAt F 1 with
  | top => exact False.elim (hn horder)
  | coe r =>
    have hder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hA 1)).mp horder
    rcases hder with ⟨hlow, hne⟩
    have he : (fun s : ℂ => F (2 - s)) = (fun s => ε * F s) := funext hFE
    have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv r f 1) he
    simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field,
      smul_eq_mul, show (2 - 1 : ℂ) = 1 by norm_num] at hd
    have hm : ((-1 : ℂ)^r - ε) * iteratedDeriv r F 1 = 0 := by
      rw [sub_mul, hd, sub_self]
    have hsign : ε = (-1 : ℂ)^r :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne)).symm
    exact ⟨r, rfl, hsign⟩

#print axioms GPT6WeakBSD.finite_central_order_and_root_sign
end GPT6WeakBSD
