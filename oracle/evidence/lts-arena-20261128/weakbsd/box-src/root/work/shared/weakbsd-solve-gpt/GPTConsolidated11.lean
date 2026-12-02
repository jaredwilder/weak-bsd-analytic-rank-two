import FormalConjectures.Millennium.BSD
import Mathlib
/-! One-level descent of the torsion-free Mordell–Weil quotient. -/
namespace GPTConsolidatedDirect

abbrev FreePart (A : Type) [AddCommGroup A] := A ⧸ Submodule.torsion ℤ A

noncomputable def freeDescent (A : Type) [AddCommGroup A] (p : ℕ) :=
  Nat.card (FreePart A ⧸
    (nsmulAddMonoidHom p : FreePart A →+ FreePart A).range)

theorem free_descent_card (A : Type) [AddCommGroup A] [Module.Finite ℤ A]
    (p : ℕ) : freeDescent A p = p ^ Module.finrank ℤ A := by
  unfold freeDescent
  change (nsmulAddMonoidHom (α := FreePart A) p).range.index = _
  rw [AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl _)]

theorem weakBSD_of_direct_descent
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (a : ℕ) (ha : meromorphicOrderAt L 1 = a)
    (hd : freeDescent E.Point 2 = 2^a) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  rw [free_descent_card] at hd
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) hd
  exact ⟨L, hL, ha.trans (by rw [he])⟩

theorem weakBSD_iff_direct_descent
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (a : ℕ) (ha : meromorphicOrderAt L 1 = a) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ freeDescent E.Point 2 = 2^a := by
  constructor
  · rintro ⟨M,hM,hm⟩
    have he := meromorphicOrderAt_congr (hL.unique hM 1)
    rw [ha,hm] at he
    have h : a = Module.finrank ℤ E.Point := by exact_mod_cast he
    rw [free_descent_card, h]
  · exact weakBSD_of_direct_descent E L hL a ha

#print axioms free_descent_card
#print axioms weakBSD_of_direct_descent
#print axioms weakBSD_iff_direct_descent
end GPTConsolidatedDirect
