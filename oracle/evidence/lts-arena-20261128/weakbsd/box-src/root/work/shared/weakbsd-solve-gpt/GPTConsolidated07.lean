import Mathlib
/-! An upper bound for every torsion layer from the cardinality of the first layer. -/
namespace GPTConsolidatedTorsion

abbrev Layer (A : Type) [AddCommGroup A] (n : ℕ) :=
  {x : A // (2^n : ℕ) • x = 0}

theorem layer_card_bound (A : Type) [AddCommGroup A]
    [Finite (Layer A 1)] (n : ℕ) :
    Finite (Layer A n) ∧ Nat.card (Layer A n) ≤ (Nat.card (Layer A 1))^n := by
  classical
  induction n with
  | zero =>
    have e : Layer A 0 ≃ Unit := {
      toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun x ↦ Subtype.ext (by simpa using x.2.symm)
      right_inv := fun _ ↦ rfl }
    haveI : Finite (Layer A 0) := Finite.of_equiv Unit e.symm
    exact ⟨inferInstance, by rw [Nat.card_congr e]; simp⟩
  | succ n ih =>
    letI : Finite (Layer A n) := ih.1
    let half (z : A) : A := if h : ∃ w : A, (2:ℕ) • w = z then h.choose else 0
    have hh (x : A) : (2:ℕ) • half (2 • x) = 2 • x := by
      unfold half
      rw [dif_pos (show ∃ w : A, (2:ℕ) • w = 2 • x from ⟨x,rfl⟩)]
      exact (show ∃ w : A, (2:ℕ) • w = 2 • x from ⟨x,rfl⟩).choose_spec
    let f : Layer A (n+1) → Layer A n × Layer A 1 := fun x ↦
      (⟨2 • x.1, by rw [smul_smul, ← pow_succ]; exact x.2⟩,
       ⟨x.1 - half (2 • x.1), by
         rw [pow_one, nsmul_sub, hh, sub_self]⟩)
    have hi : Function.Injective f := by
      intro x y he
      have h1 : (2:ℕ) • x.1 = 2 • y.1 := congrArg (fun p ↦ p.1.1) he
      have h2 : x.1 - half (2 • x.1) = y.1 - half (2 • y.1) :=
        congrArg (fun p ↦ p.2.1) he
      apply Subtype.ext
      rw [h1] at h2
      exact sub_left_inj.mp h2
    haveI : Finite (Layer A (n+1)) := Finite.of_injective f hi
    refine ⟨inferInstance, ?_⟩
    calc Nat.card (Layer A (n+1)) ≤ Nat.card (Layer A n × Layer A 1) :=
          Nat.card_le_card_of_injective f hi
      _ = Nat.card (Layer A n) * Nat.card (Layer A 1) := Nat.card_prod _ _
      _ ≤ (Nat.card (Layer A 1))^(n+1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih.2

theorem small_first_layer_four_test (A : Type) [AddCommGroup A]
    [Finite (Layer A 1)] (h : Nat.card (Layer A 1) ≤ 2) (N : ℕ) :
    ∃ k : ℕ, Nat.card (Layer A (N+k)) < 4^k := by
  refine ⟨N+1, ?_⟩
  apply lt_of_le_of_lt (layer_card_bound A (N+(N+1))).2
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h _)
  rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

#print axioms layer_card_bound
#print axioms small_first_layer_four_test
end GPTConsolidatedTorsion
