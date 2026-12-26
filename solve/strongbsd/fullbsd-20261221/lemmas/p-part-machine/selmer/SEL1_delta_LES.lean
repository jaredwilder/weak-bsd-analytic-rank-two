-- MACHINE-GAP: attack door has no kernel (pool box 67428895 deleted, `attack --fearless` -> NO_KERNEL); continuous-cohomology LES is new foundation, hand-written and fired by offense_probe on box 67380529.
import Mathlib

/-!
# Low-degree long exact sequence of continuous group cohomology (discrete modules)

`G` is any topological group (e.g. `Field.absoluteGaloisGroup ℚ` with the Krull topology).
A *discrete* `G`-module is an abelian group with a distributive `G`-action whose orbit maps
`g ↦ g • a` are locally constant (= continuous for the discrete topology on `A`).

`H¹(G, A)` is continuous crossed homomorphisms modulo principal ones.  For a short exact sequence
`0 → A → B → C → 0` we build the connecting map `δ : C^G → H¹(G, A)`,
`δ c = [σ ↦ σ • s c - s c]` for any set-theoretic section `s`, and prove exactness of
`0 → A^G → B^G → C^G → H¹(G,A) → H¹(G,B) → H¹(G,C)`.
-/

namespace OAI.Selmer

open Function

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- A discrete (continuous) `G`-module: every orbit map is locally constant. -/
class DiscreteAction (A : Type*) [AddCommGroup A] [DistribMulAction G A] : Prop where
  lc : ∀ a : A, IsLocallyConstant (fun g : G => g • a)

section Defs

variable (A : Type*) [AddCommGroup A] [DistribMulAction G A]

/-- `G`-invariants `A^G`. -/
def inv : AddSubgroup A where
  carrier := {a | ∀ g : G, g • a = a}
  zero_mem' := fun g => smul_zero g
  add_mem' := fun ha hb g => by rw [smul_add, ha g, hb g]
  neg_mem' := fun ha g => by rw [smul_neg, ha g]

/-- Continuous (= locally constant) crossed homomorphisms. -/
def Z1 : AddSubgroup (G → A) where
  carrier := {f | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + g • f h}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨h1.comp₂ h2 (· + ·), fun g h => ?_⟩
    simp only [Pi.add_apply, c1, c2, smul_add]
    abel
  neg_mem' := by
    rintro f ⟨h1, c1⟩
    refine ⟨h1.comp (fun a => -a), fun g h => ?_⟩
    simp only [Pi.neg_apply, c1, smul_neg]
    abel

/-- Principal crossed homomorphisms `σ ↦ σ • a - a`. -/
def B1 : AddSubgroup (Z1 G A) where
  carrier := {z | ∃ a : A, ∀ g : G, (z : G → A) g = g • a - a}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g => ?_⟩
    simp only [AddSubgroup.coe_add, Pi.add_apply, ha, hb, smul_add]
    abel
  neg_mem' := by
    rintro z ⟨a, ha⟩
    refine ⟨-a, fun g => ?_⟩
    simp only [AddSubgroup.coe_neg, Pi.neg_apply, ha, smul_neg]
    abel

lemma mem_inv (a : A) : a ∈ inv G A ↔ ∀ g : G, g • a = a := Iff.rfl

lemma mem_Z1 (f : G → A) :
    f ∈ Z1 G A ↔ IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + g • f h := Iff.rfl

lemma mem_B1 (z : Z1 G A) : z ∈ B1 G A ↔ ∃ a : A, ∀ g : G, (z : G → A) g = g • a - a :=
  Iff.rfl

/-- Continuous `H¹(G, A)` in the crossed-homomorphism picture. -/
def H1 : Type _ := Z1 G A ⧸ B1 G A

instance : AddCommGroup (H1 G A) := inferInstanceAs (AddCommGroup (Z1 G A ⧸ B1 G A))

/-- The class of a cocycle. -/
def H1.mk : Z1 G A →+ H1 G A := QuotientAddGroup.mk' (B1 G A)

lemma H1.mk_surjective : Surjective (H1.mk G A) := QuotientAddGroup.mk'_surjective _

lemma H1.mk_eq_zero (z : Z1 G A) :
    H1.mk G A z = 0 ↔ ∃ a : A, ∀ g : G, (z : G → A) g = g • a - a :=
  QuotientAddGroup.eq_zero_iff z

variable {G A} in
lemma inv_smul (c : inv G A) (g : G) : g • (c : A) = c := (mem_inv G A _).1 c.2 g

variable {A} in
lemma Z1.crossed (z : Z1 G A) (g h : G) :
    (z : G → A) (g * h) = (z : G → A) g + g • (z : G → A) h := ((mem_Z1 G A _).1 z.2).2 g h

variable {A} in
lemma Z1.lc (z : Z1 G A) : IsLocallyConstant (z : G → A) := ((mem_Z1 G A _).1 z.2).1

end Defs

section Functoriality

variable {G}
variable {A B : Type*} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B]
  [DistribMulAction G B]

/-- Induced map on invariants. -/
def invMap (f : A →+[G] B) : inv G A →+ inv G B where
  toFun a := ⟨f (a : A), (mem_inv G B _).2 fun g => by rw [← map_smul, inv_smul a g]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f (a : A) (b : A))

@[simp] lemma invMap_coe (f : A →+[G] B) (a : inv G A) :
    ((invMap f a : inv G B) : B) = f a := rfl

/-- Induced map on cocycles. -/
def Z1map (f : A →+[G] B) : Z1 G A →+ Z1 G B where
  toFun z := ⟨fun g => f ((z : G → A) g), (mem_Z1 G B _).2 ⟨(Z1.lc G z).comp f, fun g h => by
    rw [Z1.crossed G z, map_add, map_smul]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)

@[simp] lemma Z1map_apply (f : A →+[G] B) (z : Z1 G A) (g : G) :
    ((Z1map f z : Z1 G B) : G → B) g = f ((z : G → A) g) := rfl

lemma Z1map_B1 (f : A →+[G] B) : B1 G A ≤ (B1 G B).comap (Z1map f) := by
  intro z hz
  obtain ⟨a, ha⟩ := (mem_B1 G A z).1 hz
  exact (mem_B1 G B _).2 ⟨f a, fun g => by rw [Z1map_apply, ha, map_sub, map_smul]⟩

/-- Induced map on `H¹`. -/
def H1map (f : A →+[G] B) : H1 G A →+ H1 G B :=
  QuotientAddGroup.map (B1 G A) (B1 G B) (Z1map f) (Z1map_B1 f)

@[simp] lemma H1map_mk (f : A →+[G] B) (z : Z1 G A) :
    H1map f (H1.mk G A z) = H1.mk G B (Z1map f z) := rfl

end Functoriality

section Connecting

variable {G}
variable {A B C : Type*} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B]
  [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C]

/-- A short exact sequence `0 → A → B → C → 0` of `G`-modules. -/
structure ShortExact (f : A →+[G] B) (g : B →+[G] C) : Prop where
  inj : Injective f
  surj : Surjective g
  exact : ∀ b, g b = 0 ↔ ∃ a, f a = b

variable {f : A →+[G] B} {g : B →+[G] C}

/-- The preimage along `f` (a two-sided inverse on `range f`). -/
noncomputable def pre (f : A →+[G] B) : B → A := invFun f

lemma f_pre (hs : ShortExact f g) (b : B) (hb : g b = 0) : f (pre f b) = b :=
  invFun_eq ((hs.exact b).1 hb)

lemma g_f (hs : ShortExact f g) (a : A) : g (f a) = 0 := (hs.exact (f a)).2 ⟨a, rfl⟩

lemma g_cob (b : B) (hb : ∀ σ : G, σ • g b = g b) (σ : G) : g (σ • b - b) = 0 := by
  rw [map_sub, map_smul, hb σ, sub_self]

variable [DiscreteAction G B]

/-- The cocycle `σ ↦ f⁻¹(σ • b - b)` attached to a lift `b` of an invariant element. -/
noncomputable def lift (hs : ShortExact f g) (b : B) (hb : ∀ σ : G, σ • g b = g b) : Z1 G A :=
  ⟨fun σ => pre f (σ • b - b), (mem_Z1 G A _).2 ⟨
    IsLocallyConstant.desc _ f (by
      have : (f ∘ fun σ : G => pre f (σ • b - b)) = fun σ => σ • b - b := by
        funext σ; exact f_pre hs _ (g_cob b hb σ)
      rw [this]
      exact (DiscreteAction.lc b).comp (fun x => x - b)) hs.inj,
    fun σ τ => by
      apply hs.inj
      rw [map_add, map_smul, f_pre hs _ (g_cob b hb _), f_pre hs _ (g_cob b hb _),
        f_pre hs _ (g_cob b hb _), mul_smul, smul_sub]
      abel⟩⟩

lemma f_lift (hs : ShortExact f g) (b : B) (hb : ∀ σ : G, σ • g b = g b) (σ : G) :
    f (((lift hs b hb : Z1 G A) : G → A) σ) = σ • b - b :=
  f_pre hs _ (g_cob b hb σ)

/-- Independence of the lift: two lifts give cohomologous cocycles. -/
lemma lift_indep (hs : ShortExact f g) (b b' : B) (hb : ∀ σ : G, σ • g b = g b)
    (hb' : ∀ σ : G, σ • g b' = g b') (h : g b = g b') :
    H1.mk G A (lift hs b hb) = H1.mk G A (lift hs b' hb') := by
  rw [← sub_eq_zero, ← map_sub, H1.mk_eq_zero]
  obtain ⟨a, ha⟩ := (hs.exact (b - b')).1 (by rw [map_sub, h, sub_self])
  refine ⟨a, fun σ => ?_⟩
  apply hs.inj
  rw [AddSubgroup.coe_sub, Pi.sub_apply, map_sub, f_lift, f_lift, map_sub, map_smul, ha, smul_sub]
  abel

lemma lift_add (hs : ShortExact f g) (b b' : B) (hb : ∀ σ : G, σ • g b = g b)
    (hb' : ∀ σ : G, σ • g b' = g b') (hbb : ∀ σ : G, σ • g (b + b') = g (b + b')) :
    lift hs (b + b') hbb = lift hs b hb + lift hs b' hb' := by
  apply Subtype.ext
  funext σ
  apply hs.inj
  rw [AddSubgroup.coe_add, Pi.add_apply, map_add, f_lift, f_lift, f_lift, smul_add]
  abel

lemma lift_zero (hs : ShortExact f g) (b : B) (hb : ∀ σ : G, σ • g b = g b)
    (h0 : ∀ σ : G, σ • b = b) : H1.mk G A (lift hs b hb) = 0 := by
  rw [H1.mk_eq_zero]
  exact ⟨0, fun σ => by
    apply hs.inj
    rw [f_lift, h0 σ, sub_self, smul_zero, sub_zero, map_zero]⟩

lemma surjInv_inv (hs : ShortExact f g) (c : inv G C) :
    ∀ σ : G, σ • g (surjInv hs.surj (c : C)) = g (surjInv hs.surj (c : C)) := by
  rw [surjInv_eq hs.surj]; exact inv_smul c

/-- The value of `δ` before it is packaged as a homomorphism. -/
noncomputable def deltaFun (hs : ShortExact f g) (c : inv G C) : H1 G A :=
  H1.mk G A (lift hs (surjInv hs.surj (c : C)) (surjInv_inv hs c))

/-- `δ` may be computed with ANY lift `b` of `c`. -/
lemma deltaFun_eq (hs : ShortExact f g) (c : inv G C) (b : B) (hbc : g b = c) :
    deltaFun hs c = H1.mk G A (lift hs b (by rw [hbc]; exact inv_smul c)) :=
  lift_indep hs _ _ _ _ (by rw [surjInv_eq hs.surj, hbc])

/-- **The connecting map** `δ : C^G → H¹(G, A)`, `δ c = [σ ↦ σ • s c - s c]`. -/
noncomputable def delta (hs : ShortExact f g) : inv G C →+ H1 G A where
  toFun := deltaFun hs
  map_zero' := by
    rw [deltaFun_eq hs 0 0 (map_zero g)]
    exact lift_zero hs 0 _ (fun σ => smul_zero σ)
  map_add' c c' := by
    have hsum : g (surjInv hs.surj (c : C) + surjInv hs.surj (c' : C)) = ((c + c' : inv G C) : C) := by
      rw [map_add, surjInv_eq hs.surj, surjInv_eq hs.surj]; rfl
    rw [deltaFun_eq hs (c + c') _ hsum,
      lift_add hs _ _ (surjInv_inv hs c) (surjInv_inv hs c'), map_add]
    rfl

lemma delta_eq (hs : ShortExact f g) (c : inv G C) (b : B) (hbc : g b = c) :
    delta hs c = H1.mk G A (lift hs b (by rw [hbc]; exact inv_smul c)) :=
  deltaFun_eq hs c b hbc

/-! ## Exactness -/

/-- exactness at `A^G`: `A^G → B^G` is injective. -/
theorem exact_A (hs : ShortExact f g) : Injective (invMap (G := G) f) := fun _ _ h =>
  Subtype.ext (hs.inj (congrArg Subtype.val h))

/-- exactness at `B^G`: `ker (B^G → C^G) = image of A^G`. -/
theorem exact_B (hs : ShortExact f g) (y : inv G B) :
    invMap g y = 0 ↔ ∃ x : inv G A, invMap f x = y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (hs.exact y).1 (congrArg Subtype.val h)
    refine ⟨⟨a, (mem_inv G A _).2 fun σ => hs.inj ?_⟩, Subtype.ext ha⟩
    rw [map_smul, ha, inv_smul y σ]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (g_f hs _)

/-- exactness at `C^G`: `ker δ = image of B^G`. -/
theorem exact_C (hs : ShortExact f g) (c : inv G C) :
    delta hs c = 0 ↔ ∃ y : inv G B, invMap g y = c := by
  constructor
  · intro h
    rw [delta_eq hs c (surjInv hs.surj (c : C)) (surjInv_eq hs.surj _), H1.mk_eq_zero] at h
    obtain ⟨a, ha⟩ := h
    refine ⟨⟨surjInv hs.surj (c : C) - f a, (mem_inv G B _).2 fun σ => ?_⟩, Subtype.ext ?_⟩
    · have e := congrArg f (ha σ)
      rw [f_lift, map_sub, map_smul] at e
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp e
    · change g (surjInv hs.surj (c : C) - f a) = c
      rw [map_sub, surjInv_eq hs.surj, g_f hs, sub_zero]
  · rintro ⟨y, rfl⟩
    rw [delta_eq hs _ (y : B) rfl]
    exact lift_zero hs _ _ (inv_smul y)

/-- exactness at `H¹(G, A)`: `ker (H¹ f) = image of δ`. -/
theorem exact_H1A (hs : ShortExact f g) (x : H1 G A) :
    H1map f x = 0 ↔ ∃ c : inv G C, delta hs c = x := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G A x
  constructor
  · intro h
    rw [H1map_mk, H1.mk_eq_zero] at h
    obtain ⟨b, hb⟩ := h
    have hinv : ∀ σ : G, σ • g b = g b := fun σ => by
      have e := congrArg g (hb σ)
      rw [Z1map_apply, g_f hs, map_sub, map_smul] at e
      exact (sub_eq_zero.mp e.symm)
    refine ⟨⟨g b, (mem_inv G C _).2 hinv⟩, ?_⟩
    rw [delta_eq hs ⟨g b, (mem_inv G C _).2 hinv⟩ b rfl]
    congr 1
    apply Subtype.ext
    funext σ
    apply hs.inj
    rw [f_lift, ← hb σ, Z1map_apply]
  · rintro ⟨c, hc⟩
    rw [← hc, delta_eq hs c (surjInv hs.surj (c : C)) (surjInv_eq hs.surj _), H1map_mk,
      H1.mk_eq_zero]
    exact ⟨surjInv hs.surj (c : C), fun σ => by rw [Z1map_apply, f_lift]⟩

/-- exactness at `H¹(G, B)`: `ker (H¹ g) = image of H¹ f`. -/
theorem exact_H1B (hs : ShortExact f g) (y : H1 G B) :
    H1map g y = 0 ↔ ∃ x : H1 G A, H1map f x = y := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G B y
  constructor
  · intro h
    rw [H1map_mk, H1.mk_eq_zero] at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨b, rfl⟩ := hs.surj c
    have hk : ∀ σ : G, g ((z : G → B) σ - (σ • b - b)) = 0 := fun σ => by
      have e := hc σ
      rw [Z1map_apply] at e
      rw [map_sub, e, map_sub, map_smul, sub_self]
    let w : Z1 G A := ⟨fun σ => pre f ((z : G → B) σ - (σ • b - b)), (mem_Z1 G A _).2 ⟨
      IsLocallyConstant.desc _ f (by
        have : (f ∘ fun σ : G => pre f ((z : G → B) σ - (σ • b - b))) =
            fun σ => (z : G → B) σ - (σ • b - b) := by
          funext σ; exact f_pre hs _ (hk σ)
        rw [this]
        exact (Z1.lc G z).comp₂ ((DiscreteAction.lc b).comp (fun x => x - b)) (· - ·)) hs.inj,
      fun σ τ => by
        apply hs.inj
        rw [map_add, map_smul, f_pre hs _ (hk _), f_pre hs _ (hk _), f_pre hs _ (hk _),
          Z1.crossed G z, mul_smul, smul_sub, smul_sub]
        abel⟩⟩
    refine ⟨H1.mk G A w, ?_⟩
    rw [H1map_mk, ← sub_eq_zero, ← map_sub, H1.mk_eq_zero]
    refine ⟨-b, fun σ => ?_⟩
    rw [AddSubgroup.coe_sub, Pi.sub_apply, Z1map_apply]
    change f (pre f ((z : G → B) σ - (σ • b - b))) - (z : G → B) σ = _
    rw [f_pre hs _ (hk σ), smul_neg]
    abel
  · rintro ⟨x, hx⟩
    rw [← hx]
    obtain ⟨w, rfl⟩ := H1.mk_surjective G A x
    rw [H1map_mk, H1map_mk, H1.mk_eq_zero]
    exact ⟨0, fun σ => by rw [Z1map_apply, Z1map_apply, g_f hs, smul_zero, sub_zero]⟩

end Connecting

/-! ## The case of the absolute Galois group of `ℚ` -/

example {A B C : Type} [AddCommGroup A] [DistribMulAction (Field.absoluteGaloisGroup ℚ) A]
    [AddCommGroup B] [DistribMulAction (Field.absoluteGaloisGroup ℚ) B]
    [DiscreteAction (Field.absoluteGaloisGroup ℚ) B]
    [AddCommGroup C] [DistribMulAction (Field.absoluteGaloisGroup ℚ) C]
    {f : A →+[Field.absoluteGaloisGroup ℚ] B} {g : B →+[Field.absoluteGaloisGroup ℚ] C}
    (hs : ShortExact f g) (c : inv (Field.absoluteGaloisGroup ℚ) C) :
    delta hs c = 0 ↔ ∃ y, invMap g y = c := exact_C hs c

end OAI.Selmer

#print axioms OAI.Selmer.delta
#print axioms OAI.Selmer.exact_A
#print axioms OAI.Selmer.exact_B
#print axioms OAI.Selmer.exact_C
#print axioms OAI.Selmer.exact_H1A
#print axioms OAI.Selmer.exact_H1B
