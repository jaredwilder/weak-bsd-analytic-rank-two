import Mathlib

/-! Duality of kernel and cokernel: for an endomorphism t of an abelian group A, the characters killed by
the dual of t are exactly the characters of coker t: ker(t^dual) = (coker t)^dual. Applied to T = gamma - 1
on Sel_{p^infty}(E/Q_infty), the Gamma-invariants of the compact dual X are the dual of the Gamma-coinvariants
of Sel - the swap that turns Mazur's formula for X (I110b) into a statement about Sel. -/

open CharacterModule

section Dual
variable {A : Type*} [AddCommGroup A]

/-- the characters of A vanishing on t(A). -/
def killedChars (t : A →+ A) : AddSubgroup (A →+ AddCircle (1 : ℚ)) where
  carrier := {c | c.comp t = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.add_comp, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.neg_comp, ha, neg_zero]

/-- **ker(t^dual) = (coker t)^dual**: characters killed by composing with t are the characters of A/t(A). -/
noncomputable def killedCharsEquiv (t : A →+ A) :
    killedChars t ≃+ (A ⧸ t.range →+ AddCircle (1 : ℚ)) where
  toFun c := QuotientAddGroup.lift t.range c.1 (by
    rintro _ ⟨x, rfl⟩
    have := congrArg (fun f => f x) c.2
    simpa using this)
  invFun d := ⟨d.comp (QuotientAddGroup.mk' t.range), by
    show (d.comp (QuotientAddGroup.mk' t.range)).comp t = 0
    ext x
    show d (QuotientAddGroup.mk' t.range (t x)) = 0
    have h0 : QuotientAddGroup.mk' t.range (t x) = 0 :=
      (QuotientAddGroup.eq_zero_iff (t x)).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
    rw [h0, map_zero]⟩
  left_inv c := by ext x; rfl
  right_inv d := by ext x; rfl
  map_add' c d := by ext x; rfl

theorem card_killedChars (t : A →+ A) :
    Nat.card (killedChars t) = Nat.card (A ⧸ t.range →+ AddCircle (1 : ℚ)) :=
  Nat.card_congr (killedCharsEquiv t).toEquiv

end Dual


section Dual2
variable {A : Type*} [AddCommGroup A] (t : A →+ A)

/-- t^dual : c |-> c . t. -/
def dualT : (A →+ AddCircle (1 : ℚ)) →+ (A →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t
  map_zero' := AddMonoidHom.zero_comp t
  map_add' a b := AddMonoidHom.add_comp a b t

/-- restriction of characters to ker t. -/
def restrictT : (A →+ AddCircle (1 : ℚ)) →+ (t.ker →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t.ker.subtype
  map_zero' := AddMonoidHom.zero_comp _
  map_add' a b := AddMonoidHom.add_comp a b _

theorem restrictT_surjective : Function.Surjective (restrictT t) := fun c =>
  dual_surjective_of_injective (R := ℤ) (t.ker.subtype.toIntLinearMap) Subtype.val_injective c

theorem range_dualT_eq_ker_restrictT : (dualT t).range = (restrictT t).ker := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext x
    show d (t x.1) = 0
    rw [(AddMonoidHom.mem_ker).mp x.2, map_zero]
  · intro hc
    have hck : t.ker ≤ c.ker := fun x hx => by
      have := congrArg (fun f : t.ker →+ AddCircle (1 : ℚ) => f ⟨x, hx⟩) ((AddMonoidHom.mem_ker).mp hc)
      exact this
    let c₀ : A ⧸ t.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift t.ker c hck
    let e := QuotientAddGroup.quotientKerEquivRange t
    let c₁ : t.range →+ AddCircle (1 : ℚ) := c₀.comp e.symm.toAddMonoidHom
    obtain ⟨d, hd⟩ := dual_surjective_of_injective (R := ℤ) (t.range.subtype.toIntLinearMap)
      Subtype.val_injective c₁
    refine ⟨d, ?_⟩
    ext x
    have h1 : d (t x) = c₁ ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ :=
      congrArg (fun f : t.range →+ AddCircle (1 : ℚ) => f ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩) hd
    have h2 : e.symm ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ = (x : A ⧸ t.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    show d (t x) = c x
    rw [h1]
    show c₀ (e.symm ⟨t x, _⟩) = c x
    rw [h2]
    rfl

/-- **coker(t^dual) = (ker t)^dual**. -/
noncomputable def cokerDualEquiv :
    ((A →+ AddCircle (1 : ℚ)) ⧸ (dualT t).range) ≃+ (t.ker →+ AddCircle (1 : ℚ)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_dualT_eq_ker_restrictT t)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (restrictT_surjective t))

end Dual2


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


/-- if the character group of A is finite then A is finite (A embeds in its double dual). -/
theorem finite_of_finite_dual (A : Type) [AddCommGroup A] [Finite (A →+ QZ)] : Finite A := by
  haveI := finite_chars (A →+ QZ)
  let ev : A → ((A →+ QZ) →+ QZ) := fun x =>
    { toFun := fun c => c x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine Finite.of_injective ev ?_
  intro x y h
  have hc : ∀ c : CharacterModule A, c (x - y) = 0 := fun c => by
    have := congrArg (fun f : (A →+ QZ) →+ QZ => f c) h
    change c x = c y at this
    rw [map_sub, this, sub_self]
  exact sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply hc)

/-- **the duality transfer of the Euler characteristic**: if on the dual X = Hom(V, Q/Z) the dual map of t
satisfies #coker = #ker * c (both finite), then on V itself ker t and coker t are finite and
#ker t = #coker t * c. -/
theorem dual_euler_transfer {V : Type} [AddCommGroup V] (t : V →+ V)
    [hk : Finite (dualT t).ker] [hc : Finite ((V →+ QZ) ⧸ (dualT t).range)] {c : ℕ}
    (h : Nat.card ((V →+ QZ) ⧸ (dualT t).range) = Nat.card (dualT t).ker * c) :
    Finite t.ker ∧ Finite (V ⧸ t.range) ∧ Nat.card t.ker = Nat.card (V ⧸ t.range) * c := by
  have ekill : (dualT t).ker = killedChars t := by
    ext d; simp only [AddMonoidHom.mem_ker]; rfl
  let e1 : (dualT t).ker ≃+ (V ⧸ t.range →+ QZ) :=
    (AddEquiv.addSubgroupCongr ekill).trans (killedCharsEquiv t)
  let e2 := cokerDualEquiv t
  haveI : Finite (V ⧸ t.range →+ QZ) := Finite.of_equiv _ e1.toEquiv
  haveI : Finite (t.ker →+ QZ) := Finite.of_equiv _ e2.toEquiv
  haveI hq : Finite (V ⧸ t.range) := finite_of_finite_dual _
  haveI hkr : Finite t.ker := finite_of_finite_dual _
  refine ⟨hkr, hq, ?_⟩
  have c1 : Nat.card (dualT t).ker = Nat.card (V ⧸ t.range) := by
    rw [Nat.card_congr e1.toEquiv, card_chars]
  have c2 : Nat.card ((V →+ QZ) ⧸ (dualT t).range) = Nat.card t.ker := by
    rw [Nat.card_congr e2.toEquiv, card_chars]
  rw [← c2, h, c1]

#print axioms card_chars
#print axioms dual_euler_transfer
