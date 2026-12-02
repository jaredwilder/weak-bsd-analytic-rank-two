
/-- GENERAL witness link: if every torsion point of E is 2-torsion, any point with 2P ≠ 0 has infinite order.
For y² = x³ − n²x (torsion = E[2], all n) this turns the rank witness into ONE non-2-torsion point. -/
theorem nontorsion_of_torsion_le_two (E : WeierstrassCurve.Affine ℚ)
    (htor : ∀ Q : E.Point, (∃ n : ℤ, n ≠ 0 ∧ n • Q = 0) → (2 : ℤ) • Q = 0)
    (P : E.Point) (hP2 : (2 : ℤ) • P ≠ 0) : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0 := by
  intro n hn h
  exact hP2 (htor P ⟨n, hn, h⟩)

/-- THE FAMILY CLOSE, witness form: full 2-torsion, torsion = E[2], |E/2E| ≤ 15, one point with 2P ≠ 0,
an entire order-1 Λ matched to E's L-series ⇒ WeakBSD E. -/
theorem weakBSD_of_torsion2_descent15_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (htor : ∀ Q : E.Point, (∃ n : ℤ, n ≠ 0 ∧ n • Q = 0) → (2 : ℤ) • Q = 0)
    (P : E.Point) (hP2 : (2 : ℤ) • P ≠ 0)
    (Λ G : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hP := nontorsion_of_torsion_le_two E htor P hP2
  exact weakBSD_of_descent15_point_order_one E T2 hT ht hq P hP Λ G hΛ hG hG1 hmatch hord

#print axioms weakBSD_of_torsion2_descent15_order_one
