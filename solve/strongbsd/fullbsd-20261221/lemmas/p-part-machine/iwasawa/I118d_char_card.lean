import Mathlib

/-! A finite abelian group and its character group into Q/Z have the same order. Upper bound by induction
on the order (split off a cyclic subgroup, bound its characters by the n-torsion of the circle), lower bound
by double duality (characters separate points). -/

abbrev QZ := AddCircle (1 : ℚ)

theorem torsion_encard (n : ℕ) (hn : 0 < n) : {u : QZ | n • u = 0}.encard ≤ n := by
  have hreg : IsSMulRegular ℚ n := fun a b h => by
    have h' : (n : ℚ) * a = (n : ℚ) * b := by simpa [nsmul_eq_mul] using h
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h'
  exact AddCircle.card_torsion_le_of_isSMulRegular (p := (1 : ℚ)) n hn.ne' hreg

theorem torsion_finite (n : ℕ) (hn : 0 < n) : {u : QZ | n • u = 0}.Finite :=
  Set.finite_of_encard_le_coe (torsion_encard n hn)

theorem torsion_card_le (n : ℕ) (hn : 0 < n) : Nat.card {u : QZ // n • u = 0} ≤ n := by
  have e : Nat.card {u : QZ // n • u = 0} = ({u : QZ | n • u = 0}).ncard := Nat.card_coe_set_eq _
  rw [e]
  have h2 := (torsion_finite n hn).cast_ncard_eq
  have : (({u : QZ | n • u = 0}).ncard : ℕ∞) ≤ n := h2 ▸ torsion_encard n hn
  exact_mod_cast this

/-- characters of a finite group land in the |F|-torsion, so there are finitely many. -/
theorem finite_chars (F : Type*) [AddCommGroup F] [Finite F] : Finite (F →+ QZ) := by
  classical
  have hN : 0 < Nat.card F := Nat.card_pos
  haveI : Finite {u : QZ // Nat.card F • u = 0} := (torsion_finite _ hN).to_subtype
  refine Finite.of_injective (fun c : F →+ QZ => fun y : F => (⟨c y, by
    rw [← map_nsmul, card_nsmul_eq_zero', map_zero]⟩ : {u : QZ // Nat.card F • u = 0})) ?_
  intro c d h
  ext y
  exact congrArg Subtype.val (congrFun h y)

/-- characters of a cyclic group zmultiples x inject into the n-torsion, n = order of x. -/
theorem card_chars_cyclic_le {F : Type*} [AddCommGroup F] [Finite F] (x : F) :
    Nat.card (AddSubgroup.zmultiples x →+ QZ) ≤ addOrderOf x := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos x
  haveI : Finite {u : QZ // addOrderOf x • u = 0} := (torsion_finite _ hpos).to_subtype
  refine le_trans (Nat.card_le_card_of_injective (fun c => (⟨c ⟨x, AddSubgroup.mem_zmultiples x⟩, by
    rw [← map_nsmul]
    have : addOrderOf x • (⟨x, AddSubgroup.mem_zmultiples x⟩ : AddSubgroup.zmultiples x) = 0 :=
      Subtype.ext (by simp [addOrderOf_nsmul_eq_zero])
    rw [this, map_zero]⟩ : {u : QZ // addOrderOf x • u = 0})) ?_) (torsion_card_le _ hpos)
  intro c d h
  have hx : c ⟨x, AddSubgroup.mem_zmultiples x⟩ = d ⟨x, AddSubgroup.mem_zmultiples x⟩ := congrArg Subtype.val h
  ext ⟨y, hy⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  have e : (⟨k • x, hy⟩ : AddSubgroup.zmultiples x) = k • ⟨x, AddSubgroup.mem_zmultiples x⟩ := rfl
  rw [e, map_zsmul, map_zsmul, hx]


/-- **#Hom(F, Q/Z) <= #F** for finite F, by strong induction on #F. -/
theorem card_chars_le : ∀ (n : ℕ) (F : Type) [AddCommGroup F] [Finite F], Nat.card F = n →
    Nat.card (F →+ QZ) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ hF
  haveI := finite_chars F
  by_cases hs : Subsingleton F
  · haveI : Subsingleton (F →+ QZ) := ⟨fun a b => by
      ext y; rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    rw [← hF]
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩]
    exact Nat.card_pos
  · obtain ⟨x, hx⟩ : ∃ x : F, x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hs ⟨fun a b => by rw [h a, h b]⟩
    let C := AddSubgroup.zmultiples x
    haveI := finite_chars C
    let r : (F →+ QZ) →+ (C →+ QZ) :=
      { toFun := fun c => c.comp C.subtype
        map_zero' := AddMonoidHom.zero_comp _
        map_add' := fun a b => AddMonoidHom.add_comp a b _ }
    have hpos : 0 < addOrderOf x := addOrderOf_pos x
    have hne1 : addOrderOf x ≠ 1 := fun h => hx (by
      have := addOrderOf_nsmul_eq_zero x
      rwa [h, one_nsmul] at this)
    have hFC : Nat.card F = Nat.card (F ⧸ C) * addOrderOf x := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C, Nat.card_zmultiples]
    have hlt : Nat.card (F ⧸ C) < n := by
      rw [← hF, hFC]
      exact lt_mul_of_one_lt_right Nat.card_pos (by omega)
    have hker : Nat.card r.ker ≤ Nat.card (F ⧸ C) := by
      have hinj : Function.Injective (fun c : r.ker => QuotientAddGroup.lift C c.1 (fun y hy => by
          have := congrArg (fun f : C →+ QZ => f ⟨y, hy⟩) ((AddMonoidHom.mem_ker).mp c.2)
          exact this)) := by
        intro c d h
        apply Subtype.ext
        ext y
        exact congrArg (fun f : F ⧸ C →+ QZ => f (y : F ⧸ C)) h
      haveI := finite_chars (F ⧸ C)
      exact le_trans (Nat.card_le_card_of_injective _ hinj) (ih _ hlt (F ⧸ C) rfl)
    have hrange : Nat.card r.range ≤ addOrderOf x :=
      le_trans (Nat.card_le_card_of_injective (fun y : r.range => y.1) Subtype.val_injective)
        (card_chars_cyclic_le x)
    have hsplit : Nat.card (F →+ QZ) = Nat.card r.ker * Nat.card r.range := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv, mul_comm]
    rw [hsplit, ← hF, hFC]
    exact Nat.mul_le_mul hker hrange

/-- **a finite abelian group and its Q/Z-character group have the same order.** -/
theorem card_chars (F : Type) [AddCommGroup F] [Finite F] : Nat.card (F →+ QZ) = Nat.card F := by
  haveI := finite_chars F
  haveI := finite_chars (F →+ QZ)
  refine le_antisymm (card_chars_le _ F rfl) ?_
  let ev : F → ((F →+ QZ) →+ QZ) := fun x =>
    { toFun := fun c => c x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro x y h
    have hc : ∀ c : CharacterModule F, c (x - y) = 0 := fun c => by
      have := congrArg (fun f : (F →+ QZ) →+ QZ => f c) h
      change c x = c y at this
      rw [map_sub, this, sub_self]
    exact sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply hc)
  exact le_trans (Nat.card_le_card_of_injective ev hinj) (card_chars_le _ (F →+ QZ) rfl)

#print axioms card_chars_le
#print axioms card_chars
