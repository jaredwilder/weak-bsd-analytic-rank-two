-- MACHINE-GAP: no kernel behind the attack door (pool box 67428895 deleted, sequitur returns NO_KERNEL); local kernel of the control theorem reduced to finite coefficients and the points defect (local Kummer snake), on the SEL1-13 base (inlined); fired by hand with the overlay LEAN_PATH on box 67380529.
import Mathlib
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic

section I40

open TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]

/-- E(F) is n-divisible over a separably closed field in which n is invertible: [n] is a separable
isogeny, and a separable isogeny is surjective on points. This is the section s of the Kummer sequence. -/
theorem points_divisible {n : ℤ} (hn : (n : F) ≠ 0) (Q : W.Point) : ∃ P : W.Point, n • P = Q := by
  have hψ := psiFunctionField_ne_zero W hn
  haveI := (isSeparable_mulByIntIsogeny_iff W hψ).2 hn
  obtain ⟨P, hP⟩ := (mulByIntIsogeny W hψ).toPointHom_surjective Q
  refine ⟨P, ?_⟩
  rw [← hP, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap,
    Hom.id_pointMap]
end I40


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

/-! ## The Kummer map of a divisible-type `G`-module -/

section Kummer

variable {G}
variable {M : Type*} [AddCommGroup M] [DistribMulAction G M] (n : ℕ)

lemma smul_nsmul' (σ : G) (m : M) : σ • (n • m) = n • (σ • m) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, smul_zero]
  | succ k ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]

variable (M) in
/-- `M[n]`. -/
def tors : AddSubgroup M where
  carrier := {m | n • m = 0}
  zero_mem' := smul_zero n
  add_mem' := fun {a b} (ha : n • a = 0) (hb : n • b = 0) => show n • (a + b) = 0 by
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} (ha : n • a = 0) => show n • (-a) = 0 by rw [smul_neg, ha, neg_zero]

variable (M) in
/-- `n M`. -/
def mulRange : AddSubgroup M where
  carrier := {m | ∃ m', n • m' = m}
  zero_mem' := ⟨0, smul_zero n⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, smul_add n a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, smul_neg n a⟩

lemma mem_tors (m : M) : m ∈ tors M n ↔ n • m = 0 := Iff.rfl

lemma mem_mulRange (m : M) : m ∈ mulRange M n ↔ ∃ m', n • m' = m := Iff.rfl

instance tors.action : DistribMulAction G (tors M n) where
  smul σ m := ⟨σ • (m : M), (mem_tors n _).2 (by
    rw [← smul_nsmul', (mem_tors n _).1 m.2, smul_zero])⟩
  one_smul m := Subtype.ext (one_smul G (m : M))
  mul_smul σ τ m := Subtype.ext (mul_smul σ τ (m : M))
  smul_zero σ := Subtype.ext (smul_zero σ)
  smul_add σ a b := Subtype.ext (smul_add σ (a : M) (b : M))

instance mulRange.action : DistribMulAction G (mulRange M n) where
  smul σ m := ⟨σ • (m : M), (mem_mulRange n _).2 (by
    obtain ⟨m', hm'⟩ := (mem_mulRange n _).1 m.2
    exact ⟨σ • m', by rw [← smul_nsmul', hm']⟩)⟩
  one_smul m := Subtype.ext (one_smul G (m : M))
  mul_smul σ τ m := Subtype.ext (mul_smul σ τ (m : M))
  smul_zero σ := Subtype.ext (smul_zero σ)
  smul_add σ a b := Subtype.ext (smul_add σ (a : M) (b : M))

@[simp] lemma tors.coe_smul (σ : G) (m : tors M n) : ((σ • m : tors M n) : M) = σ • (m : M) := rfl

@[simp] lemma mulRange.coe_smul (σ : G) (m : mulRange M n) :
    ((σ • m : mulRange M n) : M) = σ • (m : M) := rfl

variable (G M) in
/-- The inclusion `M[n] → M`. -/
def torsIncl : tors M n →+[G] M where
  toFun m := m
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (G M) in
/-- Multiplication by `n`, `M → n M`. -/
def mulN : M →+[G] mulRange M n where
  toFun m := ⟨n • m, m, rfl⟩
  map_smul' σ m := Subtype.ext (smul_nsmul' n σ m).symm
  map_zero' := Subtype.ext (smul_zero n)
  map_add' a b := Subtype.ext (smul_add n a b)

/-- The Kummer sequence `0 → M[n] → M → n M → 0` is short exact. -/
theorem kummer_shortExact : ShortExact (torsIncl G M n) (mulN G M n) where
  inj := Subtype.val_injective
  surj := by
    rintro ⟨_, m, rfl⟩
    exact ⟨m, rfl⟩
  exact b := by
    constructor
    · intro h
      exact ⟨⟨b, (mem_tors n b).2 (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext ((mem_tors n _).1 a.2)

variable [DiscreteAction G M]

/-- The Kummer coboundary `(n M)^G → H¹(G, M[n])`. -/
noncomputable def kummerDelta : inv G (mulRange M n) →+ H1 G (tors M n) :=
  delta (kummer_shortExact n)

/-- **Kummer map** `(n M)^G / n (M^G) ↪ H¹(G, M[n])`. -/
noncomputable def kummer :
    inv G (mulRange M n) ⧸ (invMap (mulN G M n)).range →+ H1 G (tors M n) :=
  QuotientAddGroup.lift _ (kummerDelta n) (by
    rintro _ ⟨y, rfl⟩
    exact (AddMonoidHom.mem_ker).2 ((exact_C (kummer_shortExact n) _).2 ⟨y, rfl⟩))

theorem kummer_injective : Injective (kummer (G := G) (M := M) n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h : kummerDelta n c = 0 := hq
  obtain ⟨y, hy⟩ := (exact_C (kummer_shortExact n) c).1 h
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, hy⟩

/-- The Kummer class is `σ ↦ σ • Q - Q` for ANY `Q` with `n • Q = P`. -/
theorem kummerDelta_eq (c : inv G (mulRange M n)) (Q : M) (hQ : n • Q = (c : M)) :
    ∃ z : Z1 G (tors M n), kummerDelta n c = H1.mk G _ z ∧
      ∀ σ : G, (((z : G → tors M n) σ : tors M n) : M) = σ • Q - Q := by
  have hb : (mulN G M n) Q = c := Subtype.ext hQ
  refine ⟨lift (kummer_shortExact n) Q (by rw [hb]; exact inv_smul c),
    delta_eq (kummer_shortExact n) c Q hb, fun σ => ?_⟩
  exact f_lift (kummer_shortExact n) Q _ σ

/-! ### When `M` is `n`-divisible: `M^G / n M^G ↪ H¹(G, M[n])` -/

variable (G M) in
/-- `n (M^G)` inside `M^G`. -/
def nInv : AddSubgroup (inv G M) where
  carrier := {m | ∃ y : inv G M, n • y = m}
  zero_mem' := ⟨0, smul_zero n⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, smul_add n a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, smul_neg n a⟩

lemma mem_nInv (m : inv G M) : m ∈ nInv G M n ↔ ∃ y : inv G M, n • y = m := Iff.rfl

/-- `M^G → (n M)^G` when every element of `M` is divisible by `n`. -/
def toDivInv (hdiv : ∀ m : M, ∃ m', n • m' = m) : inv G M →+ inv G (mulRange M n) where
  toFun m := ⟨⟨m, hdiv m⟩, (mem_inv G _ _).2 fun σ => Subtype.ext (inv_smul m σ)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coe_nsmul_inv (y : inv G M) : ((n • y : inv G M) : M) = n • (y : M) := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddSubgroup.coe_add, ih, succ_nsmul]

/-- **Kummer map** for divisible `M`: `M^G / n M^G ↪ H¹(G, M[n])`. -/
noncomputable def kummerDiv (hdiv : ∀ m : M, ∃ m', n • m' = m) :
    inv G M ⧸ nInv G M n →+ H1 G (tors M n) :=
  QuotientAddGroup.lift _ ((kummerDelta n).comp (toDivInv n hdiv)) (by
    rintro _ ⟨y, rfl⟩
    refine (AddMonoidHom.mem_ker).2 ((exact_C (kummer_shortExact n) _).2 ⟨y, ?_⟩)
    exact Subtype.ext (Subtype.ext (coe_nsmul_inv n y).symm))

theorem kummerDiv_injective (hdiv : ∀ m : M, ∃ m', n • m' = m) :
    Injective (kummerDiv (G := G) n hdiv) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h : kummerDelta n (toDivInv n hdiv m) = 0 := hq
  obtain ⟨y, hy⟩ := (exact_C (kummer_shortExact n) _).1 h
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨y, Subtype.ext ?_⟩
  rw [coe_nsmul_inv]
  exact congrArg (fun t : inv G (mulRange M n) => ((t : mulRange M n) : M)) hy

end Kummer

/-! ## Elliptic curves: the Galois action on `E(K̄)` and the Kummer map -/

section Elliptic

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- `E(K̄)`. -/
abbrev Ebar := (W⁄(AlgebraicClosure K)).Point

/-- `E(K)`. -/
abbrev EK := (W⁄K).Point

/-- An element of `G_K` as a `K`-automorphism of `K̄`. -/
abbrev galEquiv (σ : absoluteGaloisGroup K) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

/-- The Galois action on `E(K̄)`: `σ • (x, y) = (σ x, σ y)`. -/
noncomputable instance galAction : DistribMulAction (absoluteGaloisGroup K) (Ebar W) where
  smul σ P := Point.map (W' := W) (galEquiv σ).toAlgHom P
  one_smul P := by cases P <;> rfl
  mul_smul σ τ P := by cases P <;> rfl
  smul_zero σ := rfl
  smul_add σ P Q := map_add _ P Q

lemma gal_smul_def (σ : absoluteGaloisGroup K) (P : Ebar W) :
    σ • P = Point.map (W' := W) (galEquiv σ).toAlgHom P := rfl

lemma gal_smul_some (σ : absoluteGaloisGroup K) {x y : AlgebraicClosure K}
    (h : (W⁄(AlgebraicClosure K)).Nonsingular x y) :
    σ • (Point.some x y h : Ebar W) =
      Point.some ((galEquiv σ).toAlgHom x) ((galEquiv σ).toAlgHom y)
        ((W.baseChange_nonsingular (galEquiv σ).toAlgHom.injective x y).mpr h) := rfl

lemma some_congr {x y x' y' : AlgebraicClosure K} (h : (W⁄(AlgebraicClosure K)).Nonsingular x y)
    (h' : (W⁄(AlgebraicClosure K)).Nonsingular x' y') (hx : x = x') (hy : y = y') :
    (Point.some x y h : Ebar W) = Point.some x' y' h' := by
  subst hx; subst hy; rfl

lemma gal_fix_of_coords (ρ : absoluteGaloisGroup K) {x y : AlgebraicClosure K}
    (h : (W⁄(AlgebraicClosure K)).Nonsingular x y) (hx : galEquiv ρ x = x)
    (hy : galEquiv ρ y = y) : ρ • (Point.some x y h : Ebar W) = Point.some x y h := by
  rw [gal_smul_some]
  exact some_congr W _ _ hx hy

lemma coords_of_gal_fix (ρ : absoluteGaloisGroup K) {x y : AlgebraicClosure K}
    (h : (W⁄(AlgebraicClosure K)).Nonsingular x y)
    (hP : ρ • (Point.some x y h : Ebar W) = Point.some x y h) :
    galEquiv ρ x = x ∧ galEquiv ρ y = y := by
  rw [gal_smul_some] at hP
  exact Point.some.inj hP

lemma isIntegral_bar (x : AlgebraicClosure K) : IsIntegral K x := by
  exact Algebra.IsIntegral.isIntegral x

/-- `E(K̄)` is a discrete Galois module: each point is fixed by the open subgroup
`Gal(K̄/K(x)) ∩ Gal(K̄/K(y))`. -/
instance galDiscrete : DiscreteAction (absoluteGaloisGroup K) (Ebar W) where
  lc P := by
    rcases P with _ | ⟨x, y, h⟩
    · have e : (fun σ : absoluteGaloisGroup K => σ • (Point.zero : Ebar W)) = fun _ => 0 :=
        funext fun σ => smul_zero σ
      rw [e]
      exact IsLocallyConstant.const 0
    · rw [IsLocallyConstant.iff_exists_open]
      intro σ
      haveI := IntermediateField.adjoin.finiteDimensional (isIntegral_bar x)
      haveI := IntermediateField.adjoin.finiteDimensional (isIntegral_bar y)
      let Fx : Set (absoluteGaloisGroup K) :=
        ((IntermediateField.adjoin K {x}).fixingSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
      let Fy : Set (absoluteGaloisGroup K) :=
        ((IntermediateField.adjoin K {y}).fixingSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
      have hFx : IsOpen Fx := IntermediateField.fixingSubgroup_isOpen _
      have hFy : IsOpen Fy := IntermediateField.fixingSubgroup_isOpen _
      have memx : ∀ ρ : absoluteGaloisGroup K, ρ ∈ Fx → galEquiv ρ x = x := fun ρ hρ =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ x
          (IntermediateField.mem_adjoin_simple_self K x)
      have memy : ∀ ρ : absoluteGaloisGroup K, ρ ∈ Fy → galEquiv ρ y = y := fun ρ hρ =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ y
          (IntermediateField.mem_adjoin_simple_self K y)
      have one_x : (1 : absoluteGaloisGroup K) ∈ Fx := fun _ => rfl
      have one_y : (1 : absoluteGaloisGroup K) ∈ Fy := fun _ => rfl
      refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (Fx ∩ Fy),
        (hFx.inter hFy).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
      · show σ⁻¹ * σ ∈ Fx ∩ Fy
        rw [inv_mul_cancel]
        exact ⟨one_x, one_y⟩
      · rintro τ ⟨h1, h2⟩
        have e : τ = σ * (σ⁻¹ * τ) := by group
        rw [e, mul_smul]
        congr 1
        exact gal_fix_of_coords W _ h (memx _ h1) (memy _ h2)

/-- Base change `E(K) → E(K̄)^{G_K}`. -/
noncomputable def toInv : EK W →+ inv (absoluteGaloisGroup K) (Ebar W) where
  toFun P := ⟨Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K)) P,
    (mem_inv _ _ _).2 fun σ => by
      rw [gal_smul_def, Point.map_map, Subsingleton.elim
        ((galEquiv σ).toAlgHom.comp (Algebra.ofId K (AlgebraicClosure K)))
        (Algebra.ofId K (AlgebraicClosure K))]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P Q)

lemma toInv_injective : Injective (toInv W) := fun P Q h =>
  Point.map_injective (W' := W) (Algebra.ofId K (AlgebraicClosure K)) (congrArg Subtype.val h)

/-- Galois descent for points: over a perfect field (e.g. characteristic `0`),
`E(K) = E(K̄)^{G_K}`. -/
theorem toInv_surjective [PerfectField K] : Surjective (toInv W) := by
  rintro ⟨P, hP⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have fxy : ∀ σ : absoluteGaloisGroup K, galEquiv σ x = x ∧ galEquiv σ y = y := fun σ =>
      coords_of_gal_fix W σ h ((mem_inv _ _ _).1 hP σ)
    obtain ⟨a, ha⟩ := (IntermediateField.mem_bot).1
      ((InfiniteGalois.mem_bot_iff_fixed x).2 fun σ => (fxy σ).1)
    obtain ⟨b, hb⟩ := (IntermediateField.mem_bot).1
      ((InfiniteGalois.mem_bot_iff_fixed y).2 fun σ => (fxy σ).2)
    have hab : (W⁄K).Nonsingular a b := by
      refine (W.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective a b).mp ?_
      rw [Algebra.ofId_apply, Algebra.ofId_apply, ha, hb]
      exact h
    refine ⟨Point.some a b hab, Subtype.ext ?_⟩
    change Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K)) (Point.some a b hab) =
      Point.some x y h
    rw [Point.map_some]
    simp only [Point.some.injEq, Algebra.ofId_apply]
    exact ⟨ha, hb⟩

/-- `E(K) ≅ E(K̄)^{G_K}` over a perfect field. -/
noncomputable def EKequivInv [PerfectField K] : EK W ≃+ inv (absoluteGaloisGroup K) (Ebar W) :=
  AddEquiv.ofBijective (toInv W) ⟨toInv_injective W, toInv_surjective W⟩

variable (n : ℕ)

/-- **Kummer map for an elliptic curve**, unconditional form:
`(n E(K̄))^{G_K} / n E(K) ↪ H¹(G_K, E[n])`, sending `P = n Q` to the class of `σ ↦ σ Q - Q`. -/
noncomputable def kummerEC :
    inv (absoluteGaloisGroup K) (mulRange (Ebar W) n) ⧸
      (invMap (mulN (absoluteGaloisGroup K) (Ebar W) n)).range →+
    H1 (absoluteGaloisGroup K) (tors (Ebar W) n) :=
  kummer n

theorem kummerEC_injective : Injective (kummerEC W n) := kummer_injective n

/-- `n E(K) ⊆ E(K)`. -/
def nEK : AddSubgroup (EK W) where
  carrier := {P | ∃ Q : EK W, n • Q = P}
  zero_mem' := ⟨0, smul_zero n⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, smul_add n a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, smul_neg n a⟩

lemma mem_nEK (P : EK W) : P ∈ nEK W n ↔ ∃ Q : EK W, n • Q = P := Iff.rfl

/-- **Kummer map** `E(K)/nE(K) ↪ H¹(G_K, E[n])`, for `K` perfect (e.g. a number field), given that
`E(K̄)` is `n`-divisible (multiplication by `n` on `E(K̄)` is onto). -/
noncomputable def kummerEK (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) :
    EK W ⧸ nEK W n →+ H1 (absoluteGaloisGroup K) (tors (Ebar W) n) :=
  QuotientAddGroup.lift _ ((kummerDiv n hdiv).comp
      ((QuotientAddGroup.mk' (nInv (absoluteGaloisGroup K) (Ebar W) n)).comp (toInv W))) (by
    intro P hP
    obtain ⟨Q, rfl⟩ := (mem_nEK W n P).1 hP
    refine (AddMonoidHom.mem_ker).2 ?_
    have h0 : ((toInv W (n • Q) : inv (absoluteGaloisGroup K) (Ebar W)) :
        inv (absoluteGaloisGroup K) (Ebar W) ⧸ nInv (absoluteGaloisGroup K) (Ebar W) n) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2
        ((mem_nInv n _).2 ⟨toInv W Q, (map_nsmul (toInv W) n Q).symm⟩)
    simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, h0, map_zero])

theorem kummerEK_injective [PerfectField K] (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) :
    Injective (kummerEK W n hdiv) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h1 : kummerDiv n hdiv (QuotientAddGroup.mk' _ (toInv W P)) = 0 := hq
  have h2 := (injective_iff_map_eq_zero _).1 (kummerDiv_injective n hdiv) _ h1
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 h2
  obtain ⟨Q, rfl⟩ := toInv_surjective W y
  refine (QuotientAddGroup.eq_zero_iff _).2 ((mem_nEK W n _).2 ⟨Q, toInv_injective W ?_⟩)
  rw [map_nsmul, hy]

/-- Over `ℚ`. -/
example (E : WeierstrassCurve.Affine ℚ) (n : ℕ) (hdiv : ∀ P : Ebar E, ∃ Q, n • Q = P) :
    Injective (kummerEK E n hdiv) := kummerEK_injective E n hdiv

end Elliptic

/-! ## Restriction along a continuous homomorphism, naturality of `δ` -/

section Pair

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {A A' : Type*} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup A']
  [DistribMulAction H A']

/-- A compatible pair: `φ : H →* G` continuous, `u : A →+ A'` with `u (φ h • a) = h • u a`.
(Restriction to a decomposition group composed with the map to local points.) -/
structure Compat (φ : H →* G) (u : A →+ A') : Prop where
  cont : Continuous φ
  equiv : ∀ (h : H) (a : A), u (φ h • a) = h • u a

variable {φ : H →* G}

/-- The induced map on cocycles `z ↦ u ∘ z ∘ φ`. -/
def Z1pair (u : A →+ A') (hc : Compat φ u) : Z1 G A →+ Z1 H A' where
  toFun z := ⟨fun h => u ((z : G → A) (φ h)), (mem_Z1 H A' _).2
    ⟨((Z1.lc G z).comp_continuous hc.cont).comp u, fun h₁ h₂ => by
      rw [map_mul, Z1.crossed G z, map_add, hc.equiv]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero u)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add u _ _)

@[simp] lemma Z1pair_apply (u : A →+ A') (hc : Compat φ u) (z : Z1 G A) (h : H) :
    ((Z1pair u hc z : Z1 H A') : H → A') h = u ((z : G → A) (φ h)) := rfl

lemma Z1pair_B1 (u : A →+ A') (hc : Compat φ u) : B1 G A ≤ (B1 H A').comap (Z1pair u hc) := by
  intro z hz
  obtain ⟨a, ha⟩ := (mem_B1 G A z).1 hz
  exact (mem_B1 H A' _).2 ⟨u a, fun h => by rw [Z1pair_apply, ha, map_sub, hc.equiv]⟩

/-- Restriction / change of module on `H¹`. -/
def H1pair (u : A →+ A') (hc : Compat φ u) : H1 G A →+ H1 H A' :=
  QuotientAddGroup.map (B1 G A) (B1 H A') (Z1pair u hc) (Z1pair_B1 u hc)

@[simp] lemma H1pair_mk (u : A →+ A') (hc : Compat φ u) (z : Z1 G A) :
    H1pair u hc (H1.mk G A z) = H1.mk H A' (Z1pair u hc z) := rfl

/-- On invariants. -/
def invPair (u : A →+ A') (hc : Compat φ u) : inv G A →+ inv H A' where
  toFun a := ⟨u a, (mem_inv H A' _).2 fun h => by rw [← hc.equiv, inv_smul a]⟩
  map_zero' := Subtype.ext (map_zero u)
  map_add' a b := Subtype.ext (map_add u (a : A) (b : A))

variable {B B' : Type*} [AddCommGroup B] [DistribMulAction G B] [AddCommGroup B']
  [DistribMulAction H B']

/-- Restriction commutes with change of coefficients. -/
lemma H1map_H1pair {f : A →+[G] B} {f' : A' →+[H] B'} {uA : A →+ A'} {uB : B →+ B'}
    (hA : Compat φ uA) (hB : Compat φ uB) (hcomm : ∀ a, f' (uA a) = uB (f a)) (x : H1 G A) :
    H1map f' (H1pair uA hA x) = H1pair uB hB (H1map f x) := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G A x
  rw [H1pair_mk, H1map_mk, H1map_mk, H1pair_mk]
  congr 1
  apply Subtype.ext
  funext h
  exact hcomm _

variable {C C' : Type*} [AddCommGroup C] [DistribMulAction G C] [AddCommGroup C']
  [DistribMulAction H C'] [DiscreteAction G B] [DiscreteAction H B']

/-- **Naturality of the connecting map** under restriction. -/
theorem delta_natural {f : A →+[G] B} {g : B →+[G] C} {f' : A' →+[H] B'} {g' : B' →+[H] C'}
    (hs : ShortExact f g) (hs' : ShortExact f' g') {uA : A →+ A'} {uB : B →+ B'} {uC : C →+ C'}
    (hA : Compat φ uA) (hB : Compat φ uB) (hC : Compat φ uC)
    (hf : ∀ a, f' (uA a) = uB (f a)) (hg : ∀ b, g' (uB b) = uC (g b)) (c : inv G C) :
    H1pair uA hA (delta hs c) = delta hs' (invPair uC hC c) := by
  rw [delta_eq hs c (surjInv hs.surj (c : C)) (surjInv_eq hs.surj _),
    delta_eq hs' (invPair uC hC c) (uB (surjInv hs.surj (c : C)))
      (by rw [hg, surjInv_eq hs.surj] <;> rfl), H1pair_mk]
  congr 1
  apply Subtype.ext
  funext h
  apply hs'.inj
  rw [Z1pair_apply, hf, f_lift, f_lift, map_sub, hB.equiv]

end Pair

/-! ## Selmer and Tate–Shafarevich groups, and `0 → M^G/n → Sel⁽ⁿ⁾ → Ш[n] → 0` -/

section Selmer

variable {G}
variable {M : Type*} [AddCommGroup M] [DistribMulAction G M] (n : ℕ)

lemma coe_nsmul_sub {X : Type*} [AddCommGroup X] (S : AddSubgroup X) (k : ℕ) (y : S) :
    ((k • y : S) : X) = k • (y : X) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddSubgroup.coe_add, ih, succ_nsmul]

lemma Z1.nsmul_apply {A : Type*} [AddCommGroup A] [DistribMulAction G A] (k : ℕ) (z : Z1 G A)
    (σ : G) : ((k • z : Z1 G A) : G → A) σ = k • (z : G → A) σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddSubgroup.coe_add, Pi.add_apply, ih, succ_nsmul]

/-- `n` kills `H¹(G, M[n])`. -/
lemma H1_tors_nsmul (ξ : H1 G (tors M n)) : n • ξ = 0 := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G _ ξ
  rw [← map_nsmul]
  have : n • z = 0 := by
    apply Subtype.ext
    funext σ
    rw [Z1.nsmul_apply]
    apply Subtype.ext
    rw [coe_nsmul_sub]
    exact (mem_tors n _).1 ((z : G → tors M n) σ).2
  rw [this, map_zero]

variable (G M) in
/-- The inclusion `n M → M`. -/
def rangeIncl : mulRange M n →+[G] M where
  toFun m := m
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `H¹` of a bijective `G`-map is injective. -/
lemma H1map_injective {A B : Type*} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B]
    [DistribMulAction G B] (ι : A →+[G] B) (hι : Bijective ι) : Injective (H1map ι) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := H1.mk_surjective G A x
  rw [H1map_mk, H1.mk_eq_zero] at hx
  obtain ⟨b, hb⟩ := hx
  obtain ⟨a, rfl⟩ := hι.2 b
  rw [H1.mk_eq_zero]
  refine ⟨a, fun σ => hι.1 ?_⟩
  rw [← Z1map_apply ι z σ, hb, map_sub, map_smul]

lemma nsmul_H1_eq (x : H1 G M) :
    H1map (rangeIncl G M n) (H1map (mulN G M n) x) = n • x := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G M x
  rw [H1map_mk, H1map_mk, ← map_nsmul]
  congr 1

variable {V : Type*} {H : V → Type*} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  {M' : V → Type*} [∀ v, AddCommGroup (M' v)] [∀ v, DistribMulAction (H v) (M' v)]
  {φ : ∀ v, H v →* G} {u : ∀ v, M →+ M' v}

/-- `u` restricted to `n`-torsion. -/
def torsMap {M₂ : Type*} [AddCommGroup M₂] (w : M →+ M₂) : tors M n →+ tors M₂ n where
  toFun m := ⟨w m, (mem_tors n _).2 (by rw [← map_nsmul, (mem_tors n _).1 m.2, map_zero])⟩
  map_zero' := Subtype.ext (map_zero w)
  map_add' a b := Subtype.ext (map_add w (a : M) (b : M))

lemma torsMap_compat {Hv : Type*} [Group Hv] [TopologicalSpace Hv] {Mv : Type*} [AddCommGroup Mv]
    [DistribMulAction Hv Mv] {ψ : Hv →* G} {w : M →+ Mv} (hc : Compat ψ w) :
    Compat ψ (torsMap n w) :=
  ⟨hc.cont, fun h a => Subtype.ext (hc.equiv h (a : M))⟩

variable (hc : ∀ v, Compat (φ v) (u v))

/-- The local restriction `H¹(G, M[n]) → H¹(H_v, M'_v[n]) → H¹(H_v, M'_v)`. -/
def locKummer (v : V) : H1 G (tors M n) →+ H1 (H v) (M' v) :=
  (H1map (torsIncl (H v) (M' v) n)).comp (H1pair (torsMap n (u v)) (torsMap_compat n (hc v)))

/-- **Selmer group** `Sel⁽ⁿ⁾ = {ξ ∈ H¹(G, M[n]) | ∀ v, res_v ξ ↦ 0 ∈ H¹(H_v, M'_v)}`
(equivalently `res_v ξ` lies in the local Kummer image, `mem_selmer_iff_kummer`). -/
def selmer : AddSubgroup (H1 G (tors M n)) := ⨅ v, (locKummer n hc v).ker

/-- **Tate–Shafarevich group** `Ш = ⋂_v ker (H¹(G, M) → H¹(H_v, M'_v))`. -/
def sha : AddSubgroup (H1 G M) := ⨅ v, (H1pair (u v) (hc v)).ker

lemma mem_selmer (ξ : H1 G (tors M n)) : ξ ∈ selmer n hc ↔ ∀ v, locKummer n hc v ξ = 0 := by
  simp only [selmer, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

lemma mem_sha (x : H1 G M) : x ∈ sha hc ↔ ∀ v, H1pair (u v) (hc v) x = 0 := by
  simp only [sha, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

lemma locKummer_eq (v : V) (ξ : H1 G (tors M n)) :
    locKummer n hc v ξ = H1pair (u v) (hc v) (H1map (torsIncl G M n) ξ) :=
  H1map_H1pair (torsMap_compat n (hc v)) (hc v) (fun _ => rfl) ξ

/-- The local Selmer condition is the local Kummer condition. -/
theorem mem_selmer_iff_kummer [∀ v, DiscreteAction (H v) (M' v)] (ξ : H1 G (tors M n)) :
    ξ ∈ selmer n hc ↔ ∀ v, ∃ c : inv (H v) (mulRange (M' v) n),
      kummerDelta n c = H1pair (torsMap n (u v)) (torsMap_compat n (hc v)) ξ := by
  rw [mem_selmer]
  exact forall_congr' fun v => exact_H1A (kummer_shortExact n) _

variable [DiscreteAction G M]

lemma kummer_mem_selmer (c : inv G (mulRange M n)) : kummerDelta n c ∈ selmer n hc := by
  rw [mem_selmer]
  intro v
  have e : H1map (torsIncl G M n) (kummerDelta n c) = 0 :=
    (exact_H1A (kummer_shortExact n) _).2 ⟨c, rfl⟩
  rw [locKummer_eq, e, map_zero]

/-- `(n M)^G → Sel⁽ⁿ⁾`. -/
noncomputable def kummerToSel : inv G (mulRange M n) →+ selmer n hc :=
  (kummerDelta n).codRestrict _ (kummer_mem_selmer n hc)

lemma selmer_to_sha (ξ : selmer n hc) : H1map (torsIncl G M n) (ξ : H1 G (tors M n)) ∈ sha hc := by
  rw [mem_sha]
  intro v
  rw [← locKummer_eq]
  exact (mem_selmer n hc _).1 ξ.2 v

/-- `Sel⁽ⁿ⁾ → Ш`. -/
noncomputable def selToSha : selmer n hc →+ sha hc :=
  ((H1map (torsIncl G M n)).comp (selmer n hc).subtype).codRestrict _ (selmer_to_sha n hc)

@[simp] lemma selToSha_coe (ξ : selmer n hc) :
    ((selToSha n hc ξ : sha hc) : H1 G M) = H1map (torsIncl G M n) (ξ : H1 G (tors M n)) := rfl

/-- exactness at `Sel⁽ⁿ⁾`: `ker (Sel → Ш) = Kummer image`. -/
theorem selmer_exact (ξ : selmer n hc) :
    selToSha n hc ξ = 0 ↔ ∃ c, kummerToSel n hc c = ξ := by
  constructor
  · intro h
    obtain ⟨c, hc'⟩ := (exact_H1A (kummer_shortExact n) (ξ : H1 G (tors M n))).1
      (congrArg Subtype.val h)
    exact ⟨c, Subtype.ext hc'⟩
  · rintro ⟨c, rfl⟩
    exact Subtype.ext ((exact_H1A (kummer_shortExact n) _).2 ⟨c, rfl⟩)

/-- the image of `Sel⁽ⁿ⁾` is killed by `n`. -/
theorem selToSha_nsmul (ξ : selmer n hc) : n • selToSha n hc ξ = 0 := by
  apply Subtype.ext
  rw [coe_nsmul_sub, selToSha_coe, ← map_nsmul, H1_tors_nsmul, map_zero] <;> rfl

/-- **`Sel⁽ⁿ⁾ ↠ Ш[n]`** when `M` is `n`-divisible (for `E(K̄)`: multiplication by `n` is onto). -/
theorem selToSha_onto (hdiv : ∀ m : M, ∃ m', n • m' = m) (x : sha hc) (hx : n • x = 0) :
    ∃ ξ : selmer n hc, selToSha n hc ξ = x := by
  have hX : n • (x : H1 G M) = 0 := by rw [← coe_nsmul_sub, hx] <;> rfl
  have hbij : Bijective (rangeIncl G M n) :=
    ⟨Subtype.val_injective, fun m => ⟨⟨m, hdiv m⟩, rfl⟩⟩
  have h0 : H1map (mulN G M n) (x : H1 G M) = 0 := by
    apply H1map_injective (rangeIncl G M n) hbij
    rw [nsmul_H1_eq n, hX, map_zero]
  obtain ⟨ξ, hξ⟩ := (exact_H1B (kummer_shortExact n) _).1 h0
  have hsel : ξ ∈ selmer n hc := by
    rw [mem_selmer]
    intro v
    rw [locKummer_eq, hξ]
    exact (mem_sha hc _).1 x.2 v
  exact ⟨⟨ξ, hsel⟩, Subtype.ext hξ⟩

end Selmer

/-! ## The elliptic Selmer and Tate–Shafarevich groups over a family of local fields -/

section EllipticSelmer

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
variable {L : Type*} [Field L] [Algebra K L]

variable (K L) in
/-- A chosen `K`-embedding `K̄ → L̄`. -/
noncomputable def ιbar : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift

variable (K L) in
/-- Restriction `G_L → G_K` along `ιbar` (Mathlib's continuous `mapOfAlgebra`). -/
noncomputable def resGal : absoluteGaloisGroup L →ₜ* absoluteGaloisGroup K :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (ιbar K L).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x => ((ιbar K L).commutes x).symm
  absoluteGaloisGroup.mapOfAlgebra K L

lemma resGal_comm (σ : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    ιbar K L (galEquiv (resGal K L σ) x) = galEquiv σ (ιbar K L x) := by
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (ιbar K L).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x => ((ιbar K L).commutes x).symm
  exact ((galEquiv σ).restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

/-- `E(L̄)` for `E` over `K`. -/
abbrev EbarL (L : Type*) [Field L] [Algebra K L] := (W⁄(AlgebraicClosure L)).Point

/-- `G_L` acts on `E(L̄)` (low priority: over `L = K` the instance `galAction` is used). -/
noncomputable instance (priority := 10) galActionL :
    DistribMulAction (absoluteGaloisGroup L) (EbarL W L) where
  smul σ P := Point.map (W' := W) ((galEquiv σ).toAlgHom.restrictScalars K) P
  one_smul P := by cases P <;> rfl
  mul_smul σ τ P := by cases P <;> rfl
  smul_zero σ := rfl
  smul_add σ P Q := map_add _ P Q

lemma galL_smul_def (σ : absoluteGaloisGroup L) (P : EbarL W L) :
    σ • P = Point.map (W' := W) ((galEquiv σ).toAlgHom.restrictScalars K) P := rfl

lemma galL_fix (ρ : absoluteGaloisGroup L) {x y : AlgebraicClosure L}
    (h : (W⁄(AlgebraicClosure L)).Nonsingular x y) (hx : galEquiv ρ x = x)
    (hy : galEquiv ρ y = y) : ρ • (Point.some x y h : EbarL W L) = Point.some x y h := by
  rw [galL_smul_def, Point.map_some]
  have e : ∀ (a b : AlgebraicClosure L) (ha : (W⁄(AlgebraicClosure L)).Nonsingular a b),
      a = x → b = y → (Point.some a b ha : EbarL W L) = Point.some x y h := by
    rintro a b ha rfl rfl; rfl
  exact e _ _ _ hx hy

/-- `E(L̄)` is a discrete `G_L`-module. -/
instance galDiscreteL : DiscreteAction (absoluteGaloisGroup L) (EbarL W L) where
  lc P := by
    rcases P with _ | ⟨x, y, h⟩
    · have e : (fun σ : absoluteGaloisGroup L => σ • (Point.zero : EbarL W L)) = fun _ => 0 :=
        funext fun σ => smul_zero σ
      rw [e]
      exact IsLocallyConstant.const 0
    · rw [IsLocallyConstant.iff_exists_open]
      intro σ
      haveI := IntermediateField.adjoin.finiteDimensional (isIntegral_bar (K := L) x)
      haveI := IntermediateField.adjoin.finiteDimensional (isIntegral_bar (K := L) y)
      let Fx : Set (absoluteGaloisGroup L) :=
        ((IntermediateField.adjoin L {x}).fixingSubgroup :
          Set (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
      let Fy : Set (absoluteGaloisGroup L) :=
        ((IntermediateField.adjoin L {y}).fixingSubgroup :
          Set (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
      have hFx : IsOpen Fx := IntermediateField.fixingSubgroup_isOpen _
      have hFy : IsOpen Fy := IntermediateField.fixingSubgroup_isOpen _
      have memx : ∀ ρ : absoluteGaloisGroup L, ρ ∈ Fx → galEquiv ρ x = x := fun ρ hρ =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ x
          (IntermediateField.mem_adjoin_simple_self L x)
      have memy : ∀ ρ : absoluteGaloisGroup L, ρ ∈ Fy → galEquiv ρ y = y := fun ρ hρ =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ y
          (IntermediateField.mem_adjoin_simple_self L y)
      have one_x : (1 : absoluteGaloisGroup L) ∈ Fx := fun _ => rfl
      have one_y : (1 : absoluteGaloisGroup L) ∈ Fy := fun _ => rfl
      refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (Fx ∩ Fy),
        (hFx.inter hFy).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
      · show σ⁻¹ * σ ∈ Fx ∩ Fy
        rw [inv_mul_cancel]
        exact ⟨one_x, one_y⟩
      · rintro τ ⟨h1, h2⟩
        have e : τ = σ * (σ⁻¹ * τ) := by group
        rw [e, mul_smul]
        congr 1
        exact galL_fix W _ h (memx _ h1) (memy _ h2)

variable (L) in
/-- The localization map on points `E(K̄) → E(L̄)`. -/
noncomputable def locMap : Ebar W →+ EbarL W L := Point.map (W' := W) (ιbar K L)

variable (L) in
/-- Localization is compatible with restriction `G_L → G_K`. -/
theorem locCompat : Compat (resGal K L).toMonoidHom (locMap W L) where
  cont := by
    first
    | exact map_continuous (resGal K L)
    | exact (resGal K L).continuous_toFun
  equiv σ P := by
    change Point.map (W' := W) (ιbar K L)
        (Point.map (W' := W) (galEquiv (resGal K L σ)).toAlgHom P) =
      Point.map (W' := W) ((galEquiv σ).toAlgHom.restrictScalars K)
        (Point.map (W' := W) (ιbar K L) P)
    have e : (ιbar K L).comp (galEquiv (resGal K L σ)).toAlgHom =
        ((galEquiv σ).toAlgHom.restrictScalars K).comp (ιbar K L) :=
      AlgHom.ext fun x => resGal_comm σ x
    rw [Point.map_map, Point.map_map, e]

variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)] (n : ℕ)

/-- **`Sel⁽ⁿ⁾(E/K)`** relative to the family of local fields `L_v`:
classes in `H¹(G_K, E[n])` that die in every `H¹(G_{L_v}, E(L̄_v))`. -/
noncomputable abbrev ecSel : AddSubgroup (H1 (absoluteGaloisGroup K) (tors (Ebar W) n)) :=
  selmer (φ := fun v => (resGal K (Lv v)).toMonoidHom) (u := fun v => locMap W (Lv v)) n
    (fun v => locCompat W (Lv v))

/-- **`Ш(E/K)`** relative to the family `L_v`: `⋂_v ker (H¹(G_K, E(K̄)) → H¹(G_{L_v}, E(L̄_v)))`. -/
noncomputable abbrev ecSha : AddSubgroup (H1 (absoluteGaloisGroup K) (Ebar W)) :=
  sha (φ := fun v => (resGal K (Lv v)).toMonoidHom) (u := fun v => locMap W (Lv v))
    (fun v => locCompat W (Lv v))

lemma kummerEK_mem (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) (q : EK W ⧸ nEK W n) :
    kummerEK W n hdiv q ∈ ecSel W Lv n := by
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact kummer_mem_selmer n _ (toDivInv n hdiv (toInv W P))

/-- `E(K)/nE(K) → Sel⁽ⁿ⁾(E/K)`. -/
noncomputable def ecKummerSel (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) :
    EK W ⧸ nEK W n →+ ecSel W Lv n :=
  (kummerEK W n hdiv).codRestrict _ (kummerEK_mem W Lv n hdiv)

/-- `Sel⁽ⁿ⁾(E/K) → Ш(E/K)`. -/
noncomputable abbrev ecSelToSha : ecSel W Lv n →+ ecSha W Lv :=
  selToSha (φ := fun v => (resGal K (Lv v)).toMonoidHom) (u := fun v => locMap W (Lv v)) n
    (fun v => locCompat W (Lv v))

/-- **exactness at `E(K)/nE(K)`**: the Kummer map into the Selmer group is injective. -/
theorem ecKummerSel_injective [PerfectField K] (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) :
    Injective (ecKummerSel W Lv n hdiv) := fun a b h =>
  kummerEK_injective W n hdiv (congrArg Subtype.val h)

/-- **exactness at `Sel⁽ⁿ⁾(E/K)`**: `ker (Sel → Ш) = E(K)/nE(K)`. -/
theorem ec_selmer_exact [PerfectField K] (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P)
    (ξ : ecSel W Lv n) : ecSelToSha W Lv n ξ = 0 ↔ ∃ q, ecKummerSel W Lv n hdiv q = ξ := by
  rw [selmer_exact]
  constructor
  · rintro ⟨c, hc⟩
    have hm : ((c : mulRange (Ebar W) n) : Ebar W) ∈ inv (absoluteGaloisGroup K) (Ebar W) :=
      (mem_inv _ _ _).2 fun σ => congrArg Subtype.val (inv_smul c σ)
    obtain ⟨P, hP⟩ := toInv_surjective W ⟨_, hm⟩
    refine ⟨QuotientAddGroup.mk P, ?_⟩
    rw [← hc]
    apply Subtype.ext
    change kummerDelta n (toDivInv n hdiv (toInv W P)) = kummerDelta n c
    have h1 : ((toInv W P : inv (absoluteGaloisGroup K) (Ebar W)) : Ebar W) =
        ((c : mulRange (Ebar W) n) : Ebar W) :=
      congrArg (fun t : inv (absoluteGaloisGroup K) (Ebar W) => (t : Ebar W)) hP
    have hc2 : toDivInv n hdiv (toInv W P) = c := Subtype.ext (Subtype.ext h1)
    rw [hc2]
  · rintro ⟨q, rfl⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨toDivInv n hdiv (toInv W P), Subtype.ext rfl⟩

/-- the image of `Sel⁽ⁿ⁾(E/K)` in `Ш(E/K)` is killed by `n`. -/
theorem ec_selToSha_nsmul (ξ : ecSel W Lv n) : n • ecSelToSha W Lv n ξ = 0 :=
  selToSha_nsmul n _ ξ

/-- **exactness at `Ш(E/K)[n]`**: `Sel⁽ⁿ⁾(E/K) ↠ Ш(E/K)[n]`. -/
theorem ec_selToSha_onto (hdiv : ∀ P : Ebar W, ∃ Q, n • Q = P) (x : ecSha W Lv) (hx : n • x = 0) :
    ∃ ξ : ecSel W Lv n, ecSelToSha W Lv n ξ = x :=
  selToSha_onto n _ hdiv x hx

/-- Over `ℚ`, for any family of extensions of `ℚ` (e.g. all completions `ℚ_p`, `ℝ`). -/
example (E : WeierstrassCurve.Affine ℚ) {V : Type} (Lv : V → Type) [∀ v, Field (Lv v)]
    [∀ v, Algebra ℚ (Lv v)] (n : ℕ) (hdiv : ∀ P : Ebar E, ∃ Q, n • Q = P) :
    Injective (ecKummerSel E Lv n hdiv) ∧
    (∀ ξ, ecSelToSha E Lv n ξ = 0 ↔ ∃ q, ecKummerSel E Lv n hdiv q = ξ) ∧
    (∀ x : ecSha E Lv, n • x = 0 → ∃ ξ, ecSelToSha E Lv n ξ = x) :=
  ⟨ecKummerSel_injective E Lv n hdiv, ec_selmer_exact E Lv n hdiv,
    ec_selToSha_onto E Lv n hdiv⟩

end EllipticSelmer

/-! ## Divisibility of `E(K̄)` (from `I40 points_divisible`): the sequence holds unconditionally -/

section Unconditional

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- In characteristic `0`, `E(K̄)` is `n`-divisible for every `n ≠ 0`. -/
theorem ebar_divisible [CharZero K] {n : ℕ} (hn : n ≠ 0) : ∀ P : Ebar W, ∃ Q, n • Q = P := by
  intro P
  have h : ((n : ℤ) : AlgebraicClosure K) ≠ 0 := by
    rw [Int.cast_natCast, ← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
  obtain ⟨Q, hQ⟩ := points_divisible (W⁄(AlgebraicClosure K)) h P
  exact ⟨Q, by rw [← natCast_zsmul]; exact hQ⟩

variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)]

/-- **`0 → E(K)/nE(K) → Sel⁽ⁿ⁾(E/K) → Ш(E/K)[n] → 0`**, unconditional, for an elliptic curve over
a field of characteristic `0` (e.g. a number field) and any family of extensions `L_v / K`. -/
theorem ec_descent_sequence [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    Injective (ecKummerSel W Lv n (ebar_divisible W hn)) ∧
    (∀ ξ, ecSelToSha W Lv n ξ = 0 ↔ ∃ q, ecKummerSel W Lv n (ebar_divisible W hn) q = ξ) ∧
    (∀ ξ, n • ecSelToSha W Lv n ξ = 0) ∧
    (∀ x : ecSha W Lv, n • x = 0 → ∃ ξ, ecSelToSha W Lv n ξ = x) :=
  ⟨ecKummerSel_injective W Lv n _, ec_selmer_exact W Lv n _, ec_selToSha_nsmul W Lv n,
    ec_selToSha_onto W Lv n (ebar_divisible W hn)⟩

/-- **Kummer map** `E(K)/nE(K) ↪ H¹(G_K, E[n])`, unconditional in characteristic `0`. -/
theorem kummer_EK_injective_charZero [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    Injective (kummerEK W n (ebar_divisible W hn)) :=
  kummerEK_injective W n _

/-- Over `ℚ`. -/
example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {V : Type} (Lv : V → Type)
    [∀ v, Field (Lv v)] [∀ v, Algebra ℚ (Lv v)] {n : ℕ} (hn : n ≠ 0) :
    Injective (ecKummerSel E Lv n (ebar_divisible E hn)) ∧
    (∀ ξ, ecSelToSha E Lv n ξ = 0 ↔ ∃ q, ecKummerSel E Lv n (ebar_divisible E hn) q = ξ) ∧
    (∀ ξ, n • ecSelToSha E Lv n ξ = 0) ∧
    (∀ x : ecSha E Lv, n • x = 0 → ∃ ξ, ecSelToSha E Lv n ξ = x) :=
  ec_descent_sequence E Lv hn

end Unconditional

/-! ## Inflation–restriction, the procyclic bound, and the kernel of the control map -/

section InfRes

variable {G}
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A] (N : Subgroup G) [N.Normal]

lemma subgroup_smul_def (n : N) (a : A) : n • a = (n : G) • a := rfl

/-- `A^N` is `G`-stable for `N` normal. -/
lemma inv_stable (g : G) (a : A) (ha : a ∈ inv N A) : g • a ∈ inv N A := by
  refine (mem_inv N A _).2 fun n => ?_
  have hm : g⁻¹ * (n : G) * g ∈ N := by
    have := ‹N.Normal›.conj_mem (n : G) n.2 g⁻¹
    rwa [inv_inv] at this
  have h1 : (g⁻¹ * (n : G) * g) • a = a := (mem_inv N A _).1 ha ⟨_, hm⟩
  rw [subgroup_smul_def]
  calc (n : G) • g • a = g • ((g⁻¹ * (n : G) * g) • a) := by
        rw [smul_smul, smul_smul]; congr 1; group
    _ = g • a := by rw [h1]

/-- `G/N` acts on `A^N`. -/
instance quotAction : DistribMulAction (G ⧸ N) (inv N A) where
  smul q b := Quotient.liftOn' q
    (fun g => (⟨g • (b : A), inv_stable N g (b : A) b.2⟩ : inv N A))
    (fun g₁ g₂ h => Subtype.ext (by
      have h' : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.1 h
      have h2 : (g₁⁻¹ * g₂) • (b : A) = b := (mem_inv N A _).1 b.2 ⟨_, h'⟩
      show g₁ • (b : A) = g₂ • (b : A)
      calc g₁ • (b : A) = g₁ • ((g₁⁻¹ * g₂) • (b : A)) := by rw [h2]
        _ = g₂ • (b : A) := by rw [smul_smul, mul_inv_cancel_left]))
  one_smul b := Subtype.ext (one_smul G (b : A))
  mul_smul q₁ q₂ b := by
    induction q₁ using QuotientGroup.induction_on
    induction q₂ using QuotientGroup.induction_on
    exact Subtype.ext (mul_smul _ _ (b : A))
  smul_zero q := by
    induction q using QuotientGroup.induction_on
    exact Subtype.ext (smul_zero _)
  smul_add q a b := by
    induction q using QuotientGroup.induction_on
    exact Subtype.ext (smul_add _ (a : A) (b : A))

@[simp] lemma quot_smul_coe (g : G) (b : inv N A) :
    (((g : G ⧸ N) • b : inv N A) : A) = g • (b : A) := rfl

lemma lc_of_comp_mk {X : Type*} (f : G ⧸ N → X)
    (h : IsLocallyConstant (f ∘ (QuotientGroup.mk : G → G ⧸ N))) : IsLocallyConstant f := by
  unfold IsLocallyConstant at h ⊢
  intro s
  exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (h s)

/-- Inflation on cocycles: `w ↦ (g ↦ w (g N))`. -/
def infZ : Z1 (G ⧸ N) (inv N A) →+ Z1 G A where
  toFun w := ⟨fun g => (((w : G ⧸ N → inv N A) (g : G ⧸ N)) : A), (mem_Z1 G A _).2
    ⟨((Z1.lc _ w).comp_continuous QuotientGroup.continuous_mk).comp Subtype.val, fun g h => by
      rw [QuotientGroup.mk_mul, Z1.crossed _ w] <;> rfl⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma infZ_apply (w : Z1 (G ⧸ N) (inv N A)) (g : G) :
    ((infZ N w : Z1 G A) : G → A) g = (((w : G ⧸ N → inv N A) (g : G ⧸ N)) : A) := rfl

lemma infZ_B1 : B1 (G ⧸ N) (inv N A) ≤ (B1 G A).comap (infZ N) := by
  intro w hw
  obtain ⟨b, hb⟩ := (mem_B1 _ _ w).1 hw
  exact (mem_B1 G A _).2 ⟨b, fun g => by
    rw [infZ_apply, hb]
    rfl⟩

/-- **Inflation** `H¹(G/N, A^N) → H¹(G, A)`. -/
def infH : H1 (G ⧸ N) (inv N A) →+ H1 G A :=
  QuotientAddGroup.map _ _ (infZ N) (infZ_B1 N)

@[simp] lemma infH_mk (w : Z1 (G ⧸ N) (inv N A)) :
    infH N (H1.mk _ _ w) = H1.mk G A (infZ N w) := rfl

/-- restriction to `N` is a compatible pair. -/
lemma compatSub : Compat (N.subtype) (AddMonoidHom.id A) :=
  ⟨continuous_subtype_val, fun _ _ => rfl⟩

/-- **Restriction** `H¹(G, A) → H¹(N, A)`. -/
def resH : H1 G A →+ H1 N A := H1pair (AddMonoidHom.id A) (compatSub N (A := A))

lemma Z1_one {Q B : Type*} [Group Q] [TopologicalSpace Q] [AddCommGroup B]
    [DistribMulAction Q B] (z : Z1 Q B) : (z : Q → B) 1 = 0 := by
  have h := Z1.crossed Q z 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

/-- inflation is injective. -/
theorem infH_injective : Function.Injective (infH N (A := A)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨w, rfl⟩ := H1.mk_surjective _ _ y
  rw [infH_mk, H1.mk_eq_zero] at hy
  obtain ⟨a, ha⟩ := hy
  have haN : a ∈ inv N A := (mem_inv N A _).2 fun n => by
    have h := ha (n : G)
    rw [infZ_apply, QuotientGroup.eq_one_iff (n : G) |>.2 n.2, Z1_one] at h
    rw [subgroup_smul_def]
    exact (sub_eq_zero.mp h.symm)
  rw [H1.mk_eq_zero]
  refine ⟨⟨a, haN⟩, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    exact ha g

/-- restriction kills inflated classes. -/
theorem resH_infH (y : H1 (G ⧸ N) (inv N A)) : resH N (infH N y) = 0 := by
  obtain ⟨w, rfl⟩ := H1.mk_surjective _ _ y
  rw [infH_mk]
  unfold resH
  rw [H1pair_mk, H1.mk_eq_zero]
  refine ⟨0, fun n => ?_⟩
  rw [Z1pair_apply, smul_zero, sub_zero]
  change (((w : G ⧸ N → inv N A) ((n : G) : G ⧸ N)) : A) = 0
  rw [(QuotientGroup.eq_one_iff (n : G)).2 n.2, Z1_one]
  rfl

variable [DiscreteAction G A]

/-- the cocycle `g ↦ g • a - a`. -/
def cobZ (a : A) : Z1 G A :=
  ⟨fun g => g • a - a, (mem_Z1 G A _).2 ⟨(DiscreteAction.lc a).comp (fun x => x - a),
    fun g h => by rw [mul_smul, smul_sub]; abel⟩⟩

lemma cobZ_mk (a : A) : H1.mk G A (cobZ a) = 0 := (H1.mk_eq_zero G A _).2 ⟨a, fun _ => rfl⟩

/-- **Inflation–restriction**: `ker (H¹(G,A) → H¹(N,A)) = image of H¹(G/N, A^N)`. -/
theorem infres_exact (x : H1 G A) : resH N x = 0 ↔ ∃ y, infH N y = x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ resH_infH N y⟩
  obtain ⟨z, rfl⟩ := H1.mk_surjective G A x
  unfold resH at hx
  rw [H1pair_mk, H1.mk_eq_zero] at hx
  obtain ⟨a, ha⟩ := hx
  let z' : Z1 G A := z - cobZ a
  have hz'N : ∀ n : N, (z' : G → A) n = 0 := fun n => by
    have h := ha n
    rw [Z1pair_apply] at h
    change (z : G → A) n - ((n : G) • a - a) = 0
    rw [sub_eq_zero]
    exact h
  have hz'mul : ∀ (g : G) (n : G), n ∈ N → (z' : G → A) (g * n) = (z' : G → A) g := by
    intro g n hn
    rw [Z1.crossed G z', hz'N ⟨n, hn⟩, smul_zero, add_zero]
  have hz'inv : ∀ g : G, (z' : G → A) g ∈ inv N A := fun g => (mem_inv N A _).2 fun n => by
    have hm : g⁻¹ * (n : G) * g ∈ N := by
      have := ‹N.Normal›.conj_mem (n : G) n.2 g⁻¹
      rwa [inv_inv] at this
    have e1 : (z' : G → A) ((n : G) * g) = (n : G) • (z' : G → A) g := by
      rw [Z1.crossed G z', hz'N n, zero_add]
    have e2 : (n : G) * g = g * (g⁻¹ * (n : G) * g) := by group
    rw [subgroup_smul_def, ← e1, e2, hz'mul g _ hm]
  let wf : G ⧸ N → inv N A := fun q => Quotient.liftOn' q
    (fun g => (⟨(z' : G → A) g, hz'inv g⟩ : inv N A))
    (fun g₁ g₂ h => Subtype.ext (by
      have h' : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.1 h
      show (z' : G → A) g₁ = (z' : G → A) g₂
      rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, hz'mul g₁ _ h']))
  have hwmk : ∀ g : G, wf (g : G ⧸ N) = ⟨(z' : G → A) g, hz'inv g⟩ := fun _ => rfl
  have hwlc : IsLocallyConstant wf := by
    apply lc_of_comp_mk N
    exact IsLocallyConstant.desc _ Subtype.val (Z1.lc G z') Subtype.val_injective
  let w : Z1 (G ⧸ N) (inv N A) := ⟨wf, (mem_Z1 _ _ _).2 ⟨hwlc, fun q₁ q₂ => by
    induction q₁ using QuotientGroup.induction_on with
    | H g =>
      induction q₂ using QuotientGroup.induction_on with
      | H h =>
        rw [← QuotientGroup.mk_mul, hwmk, hwmk, hwmk]
        apply Subtype.ext
        exact Z1.crossed G z' g h⟩⟩
  refine ⟨H1.mk _ _ w, ?_⟩
  rw [infH_mk]
  have hzz : infZ N w = z' := Subtype.ext (funext fun g => rfl)
  rw [hzz]
  change H1.mk G A (z - cobZ a) = _
  rw [map_sub, cobZ_mk, sub_zero]

/-! ### The procyclic bound -/

/-- On a group topologically generated by `γ`, a continuous cocycle is determined by `z γ`. -/
theorem Z1_eval_injective {Q B : Type*} [Group Q] [TopologicalSpace Q] [AddCommGroup B]
    [DistribMulAction Q B] (γ : Q) (hγ : Dense (Subgroup.zpowers γ : Set Q)) :
    Function.Injective (fun z : Z1 Q B => (z : Q → B) γ) := by
  intro z₁ z₂ h
  let d : Z1 Q B := z₁ - z₂
  have hd : (d : Q → B) γ = 0 := by
    change (z₁ : Q → B) γ - (z₂ : Q → B) γ = 0
    rw [sub_eq_zero]; exact h
  have hdinv : (d : Q → B) γ⁻¹ = 0 := by
    have e := Z1.crossed Q d γ γ⁻¹
    rw [mul_inv_cancel, Z1_one, hd, zero_add] at e
    exact (smul_eq_zero_iff_eq γ).1 e.symm
  have hk : ∀ k : ℤ, (d : Q → B) (γ ^ k) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, Z1_one]
    | succ i ih => rw [zpow_add_one, Z1.crossed Q d, ih, hd, smul_zero, add_zero]
    | pred i ih => rw [zpow_sub_one, Z1.crossed Q d, ih, hdinv, smul_zero, add_zero]
  have hS : (Subgroup.zpowers γ : Set Q) ⊆ {q | (d : Q → B) q = 0} := by
    rintro q ⟨k, rfl⟩
    exact hk k
  have hcl := closure_minimal hS ((Z1.lc Q d).isClosed_fiber 0)
  rw [hγ.closure_eq] at hcl
  have hd0 : d = 0 := Subtype.ext (funext fun q => hcl (Set.mem_univ q))
  exact sub_eq_zero.mp hd0

/-- **`#H¹(Q, B) ≤ #B`** for `Q` topologically cyclic (e.g. `Γ ≅ ℤ_p`) and `B` finite. -/
theorem card_H1_le {Q B : Type*} [Group Q] [TopologicalSpace Q] [AddCommGroup B]
    [DistribMulAction Q B] [Finite B] (γ : Q) (hγ : Dense (Subgroup.zpowers γ : Set Q)) :
    Nat.card (H1 Q B) ≤ Nat.card B := by
  have hinj := Z1_eval_injective (B := B) γ hγ
  haveI : Finite (Z1 Q B) := Finite.of_injective _ hinj
  exact (Nat.card_le_card_of_surjective (H1.mk Q B) (H1.mk_surjective Q B)).trans
    (Nat.card_le_card_of_injective _ hinj)

/-- **Kernel of the control map.** For `N ⊴ G` with `G/N` topologically cyclic (a `ℤ_p`-layer
`Γ_n = Gal(K_∞/K_n)`), the kernel of restriction `H¹(G, A) → H¹(N, A)` is finite of size at most
`#A^N`. -/
theorem card_ker_resH_le [Finite (inv N A)] (γ : G ⧸ N) (hγ : Dense (Subgroup.zpowers γ : Set (G ⧸ N))) :
    Nat.card (resH N (A := A)).ker ≤ Nat.card (inv N A) := by
  have hker : (resH N (A := A)).ker = (infH N (A := A)).range := AddSubgroup.ext fun x =>
    ⟨fun hx => (infres_exact N x).1 hx, fun ⟨y, hy⟩ => hy ▸ resH_infH N y⟩
  rw [hker, ← Nat.card_congr (AddMonoidHom.ofInjective (infH_injective N (A := A))).toEquiv]
  exact card_H1_le γ hγ

theorem finite_ker_resH [Finite (inv N A)] (γ : G ⧸ N)
    (hγ : Dense (Subgroup.zpowers γ : Set (G ⧸ N))) : Finite (resH N (A := A)).ker := by
  have hker : (resH N (A := A)).ker = (infH N (A := A)).range := AddSubgroup.ext fun x =>
    ⟨fun hx => (infres_exact N x).1 hx, fun ⟨y, hy⟩ => hy ▸ resH_infH N y⟩
  have hinj := Z1_eval_injective (B := inv N A) γ hγ
  haveI : Finite (Z1 (G ⧸ N) (inv N A)) := Finite.of_injective _ hinj
  haveI : Finite (H1 (G ⧸ N) (inv N A)) :=
    Finite.of_surjective (H1.mk _ _) (H1.mk_surjective _ _)
  rw [hker]
  exact Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective (infH N (A := A)))

end InfRes

/-! ## `#E[m] = m²` and the control kernel for `E` -/

section ECControl

open WeierstrassCurve WeierstrassCurve.Affine Field TauCeti.Isogeny

attribute [local instance] Classical.propDecidable

instance tors.discrete {Gq : Type*} [Group Gq] [TopologicalSpace Gq] {M : Type*} [AddCommGroup M]
    [DistribMulAction Gq M] [DiscreteAction Gq M] (n : ℕ) : DiscreteAction Gq (tors M n) where
  lc t := IsLocallyConstant.desc _ Subtype.val (DiscreteAction.lc (G := Gq) (t : M))
    Subtype.val_injective

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- **`#E(K̄)[m] = m²`** in characteristic `0`, `m ≠ 0` (TauCeti: `[m]` is a separable isogeny of
degree `m²` and its fibres have exactly `degree` points). -/
theorem card_tors [CharZero K] {m : ℕ} (hm : m ≠ 0) : Nat.card (tors (Ebar W) m) = m ^ 2 := by
  have h : ((m : ℤ) : AlgebraicClosure K) ≠ 0 := by
    rw [Int.cast_natCast, ← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hm)
  have hψ := psiFunctionField_ne_zero (W⁄(AlgebraicClosure K)) h
  haveI := (isSeparable_mulByIntIsogeny_iff (W⁄(AlgebraicClosure K)) hψ).2 h
  haveI := (W⁄(AlgebraicClosure K)).isIntegrallyClosed_coordinateRing
  have key : ∀ P : Ebar W, (mulByIntIsogeny (W⁄(AlgebraicClosure K)) hψ).toPointHom P =
      (m : ℤ) • P := fun P => by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap,
      Hom.id_pointMap]
  have hset : ((tors (Ebar W) m : AddSubgroup (Ebar W)) : Set (Ebar W)) =
      {P | (mulByIntIsogeny (W⁄(AlgebraicClosure K)) hψ).toPointHom P = 0} := by
    ext P
    simp only [SetLike.mem_coe, mem_tors, Set.mem_setOf_eq, key, natCast_zsmul]
  have hc := (mulByIntIsogeny (W⁄(AlgebraicClosure K)) hψ).ncard_fiber_toPointHom_eq_degree 0
  rw [degree_mulByIntIsogeny, Int.natAbs_natCast, ← hset] at hc
  rw [← hc, ← Nat.card_coe_set_eq]
  rfl

instance finite_tors [CharZero K] {m : ℕ} [NeZero m] : Finite (tors (Ebar W) m) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_tors W (NeZero.ne m)]
    exact pow_ne_zero 2 (NeZero.ne m))

/-- **Control theorem, kernel side, for `E`.** For any closed normal `N ⊴ G_K` with `G_K/N`
topologically cyclic (e.g. `N = Gal(K̄/K_∞)` for a `ℤ_p`-extension `K_∞/K`, at any layer), the kernel
of restriction `H¹(G_K, E[m]) → H¹(N, E[m])` has at most `m²` elements, uniformly in the layer. -/
theorem ec_control_kernel [CharZero K] {m : ℕ} (hm : m ≠ 0) (N : Subgroup (absoluteGaloisGroup K))
    [N.Normal] (γ : absoluteGaloisGroup K ⧸ N)
    (hγ : Dense (Subgroup.zpowers γ : Set (absoluteGaloisGroup K ⧸ N))) :
    Nat.card (resH N (A := tors (Ebar W) m)).ker ≤ m ^ 2 := by
  haveI : NeZero m := ⟨hm⟩
  haveI : Finite (inv N (tors (Ebar W) m)) := Subtype.finite
  calc Nat.card (resH N (A := tors (Ebar W) m)).ker ≤ Nat.card (inv N (tors (Ebar W) m)) :=
        card_ker_resH_le N γ hγ
    _ ≤ Nat.card (tors (Ebar W) m) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = m ^ 2 := card_tors W hm

/-- **Selmer control kernel.** The part of `Sel⁽ᵐ⁾(E/K)` killed by restriction to `N` has at most
`m²` elements, for every family of local fields and every topologically cyclic layer `G_K/N`. -/
theorem ec_selmer_control_kernel [CharZero K] {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)]
    [∀ v, Algebra K (Lv v)] {m : ℕ} (hm : m ≠ 0) (N : Subgroup (absoluteGaloisGroup K)) [N.Normal]
    (γ : absoluteGaloisGroup K ⧸ N)
    (hγ : Dense (Subgroup.zpowers γ : Set (absoluteGaloisGroup K ⧸ N))) :
    Nat.card ↥(ecSel W Lv m ⊓ (resH N (A := tors (Ebar W) m)).ker) ≤ m ^ 2 := by
  haveI : NeZero m := ⟨hm⟩
  haveI : Finite (inv N (tors (Ebar W) m)) := Subtype.finite
  haveI := finite_ker_resH N (A := tors (Ebar W) m) γ hγ
  refine le_trans ?_ (ec_control_kernel W hm N γ hγ)
  have hle : ecSel W Lv m ⊓ (resH N (A := tors (Ebar W) m)).ker ≤
      (resH N (A := tors (Ebar W) m)).ker := inf_le_right
  exact Nat.card_le_card_of_injective (AddSubgroup.inclusion hle)
    (AddSubgroup.inclusion_injective hle)

end ECControl

/-! ## The cokernel side of the control theorem

### The snake lemma for the control diagram (verbatim from `isog/I65_snake_ker.lean`) -/

section Snake
variable {S S' H H' L L' : Type*} [AddCommGroup S] [AddCommGroup S'] [AddCommGroup H]
  [AddCommGroup H'] [AddCommGroup L] [AddCommGroup L']

theorem snake_coker_le_ker (i : S →+ H) (i' : S' →+ H') (α : S →+ S') (β : H →+ H')
    (lam : H →+ L) (lam' : H' →+ L') (γ : L →+ L')
    (hsq1 : ∀ s, β (i s) = i' (α s)) (hsq2 : ∀ h, lam' (β h) = γ (lam h))
    (hex : ∀ h, lam h = 0 → ∃ s, i s = h) (hex' : ∀ s', lam' (i' s') = 0)
    (hi' : Function.Injective i') (hβ : Function.Surjective β) [Finite γ.ker] :
    Nat.card (S' ⧸ α.range) ≤ Nat.card γ.ker := by
  classical
  choose lift hlift using fun s' => hβ (i' s')
  have hk : ∀ s', lam (lift s') ∈ γ.ker := by
    intro s'
    rw [AddMonoidHom.mem_ker, ← hsq2, hlift, hex']
  let c : S' → γ.ker := fun s' => ⟨lam (lift s'), hk s'⟩
  have key : ∀ s' t', c s' = c t' → s' - t' ∈ α.range := by
    intro s' t' h
    have h1 : lam (lift s' - lift t') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    obtain ⟨s, hs⟩ := hex _ h1
    refine ⟨s, hi' ?_⟩
    rw [← hsq1, hs]
    simp [map_sub, hlift]
  let f : S' ⧸ α.range → γ.ker := fun q => c (Quotient.out q)
  have finj : Function.Injective f := by
    intro q₁ q₂ h
    have hm := key _ _ h
    rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂, QuotientAddGroup.eq]
    have e : -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) := by abel
    rw [e]
    exact α.range.neg_mem hm
  exact Nat.card_le_card_of_injective f finj

theorem snake_ker_le_ker (i : S →+ H) (i' : S' →+ H') (α : S →+ S') (β : H →+ H')
    (hsq1 : ∀ s, β (i s) = i' (α s)) (hi : Function.Injective i) [Finite β.ker] :
    Nat.card α.ker ≤ Nat.card β.ker := by
  let f : α.ker → β.ker := fun s => ⟨i s.1, by
    rw [AddMonoidHom.mem_ker, hsq1, (AddMonoidHom.mem_ker).mp s.2, map_zero]⟩
  have finj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  exact Nat.card_le_card_of_injective f finj

end Snake

/-! ### `G/N` acts on `H¹(N, A)` by conjugation; restriction lands in the invariants -/

section Conj

variable {G}
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A] (N : Subgroup G) [N.Normal]

lemma conj_mem' (g : G) (n : N) : g⁻¹ * (n : G) * g ∈ N := by
  have := ‹N.Normal›.conj_mem (n : G) n.2 g⁻¹
  rwa [inv_inv] at this

/-- `n ↦ g⁻¹ n g` on `N`. -/
def conjN (g : G) (n : N) : N := ⟨g⁻¹ * (n : G) * g, conj_mem' N g n⟩

lemma conjN_continuous (g : G) [IsTopologicalGroup G] : Continuous (conjN N g) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

lemma conjN_mul (g : G) (n₁ n₂ : N) : conjN N g (n₁ * n₂) = conjN N g n₁ * conjN N g n₂ :=
  Subtype.ext (by simp only [conjN, Subgroup.coe_mul]; group)

lemma key_conj (g : G) (n : N) (w : A) : g • ((conjN N g n) • w) = n • (g • w) := by
  rw [subgroup_smul_def, subgroup_smul_def, smul_smul, smul_smul]
  congr 1
  show g * (g⁻¹ * (n : G) * g) = (n : G) * g
  group

variable [IsTopologicalGroup G]

/-- conjugation on cocycles `(g·z)(n) = g • z(g⁻¹ n g)`. -/
def conjZ (g : G) : Z1 N A →+ Z1 N A where
  toFun z := ⟨fun n => g • (z : N → A) (conjN N g n), (mem_Z1 N A _).2
    ⟨((Z1.lc N z).comp_continuous (conjN_continuous N g)).comp (fun w => g • w), fun n₁ n₂ => by
      rw [conjN_mul, Z1.crossed N z, smul_add, key_conj]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => smul_zero g)
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add g _ _)

lemma conjZ_B1 (g : G) : B1 N A ≤ (B1 N A).comap (conjZ N g) := by
  intro z hz
  obtain ⟨a, ha⟩ := (mem_B1 N A z).1 hz
  exact (mem_B1 N A _).2 ⟨g • a, fun n => by
    change g • (z : N → A) (conjN N g n) = _
    rw [ha, smul_sub, key_conj]⟩

/-- conjugation on `H¹(N, A)`. -/
def conjH (g : G) : H1 N A →+ H1 N A :=
  QuotientAddGroup.map _ _ (conjZ N g) (conjZ_B1 N g)

@[simp] lemma conjH_mk (g : G) (z : Z1 N A) :
    conjH N g (H1.mk N A z) = H1.mk N A (conjZ N g z) := rfl

/-- **Restriction lands in the `G/N`-invariants**: `g · res x = res x`. -/
theorem resH_conj (g : G) (x : H1 G A) : conjH N g (resH N x) = resH N x := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective G A x
  unfold resH
  rw [H1pair_mk, conjH_mk, ← sub_eq_zero, ← map_sub, H1.mk_eq_zero]
  refine ⟨(z : G → A) g, fun n => ?_⟩
  have hinv : g • (z : G → A) g⁻¹ = -(z : G → A) g := by
    have h := Z1.crossed G z g g⁻¹
    rw [mul_inv_cancel, Z1_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hc : g • (z : G → A) (g⁻¹ * (n : G) * g) =
      (z : G → A) n + (n : G) • (z : G → A) g - (z : G → A) g := by
    rw [mul_assoc, Z1.crossed G z g⁻¹, Z1.crossed G z (n : G) g, smul_add, hinv, smul_inv_smul]
    abel
  change g • (z : G → A) (g⁻¹ * (n : G) * g) - (z : G → A) n =
    (n : G) • (z : G → A) g - (z : G → A) g
  rw [hc]
  abel

/-- `H¹(N, A)^{G/N}`. -/
def H1inv : AddSubgroup (H1 N A) where
  carrier := {ξ | ∀ g : G, conjH N g ξ = ξ}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
  neg_mem' := fun {a} ha g => by rw [map_neg, ha g]

/-- restriction into the invariants, the middle vertical map `β` of the control diagram. -/
def resInv : H1 G A →+ H1inv N (A := A) :=
  (resH N).codRestrict _ (fun x g => resH_conj N g x)

end Conj

/-! ### The control diagram for Selmer groups -/

section Control

variable {G} [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [DistribMulAction G M] (n : ℕ) (N : Subgroup G) [N.Normal]
variable {V : Type*} {H : V → Type*} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  {M' : V → Type*} [∀ v, AddCommGroup (M' v)] [∀ v, DistribMulAction (H v) (M' v)]
  {φ : ∀ v, H v →* G} {u : ∀ v, M →+ M' v} (hc : ∀ v, Compat (φ v) (u v))
variable {W' : Type*} {H₂ : W' → Type*} [∀ w, Group (H₂ w)] [∀ w, TopologicalSpace (H₂ w)]
  {M₂ : W' → Type*} [∀ w, AddCommGroup (M₂ w)] [∀ w, DistribMulAction (H₂ w) (M₂ w)]
  {φ₂ : ∀ w, H₂ w →* N} {u₂ : ∀ w, M →+ M₂ w} (hc₂ : ∀ w, Compat (φ₂ w) (u₂ w))

/-- the global-to-local map `λ` at the bottom level (`G = G_{K_n}`). -/
def lamG : H1 G (tors M n) →+ ((v : V) → H1 (H v) (M' v)) :=
  Pi.addMonoidHom fun v => locKummer n hc v

/-- the global-to-local map `λ'` at the top level (`N = G_{K_∞}`), on the invariants. -/
def lamN : H1inv N (A := tors M n) →+ ((w : W') → H1 (H₂ w) (M₂ w)) :=
  (Pi.addMonoidHom fun w => locKummer n hc₂ w).comp (H1inv N (A := tors M n)).subtype

/-- `Sel⁽ⁿ⁾(N)^{G/N}` inside `H¹(N, M[n])^{G/N}`. -/
def selInv : AddSubgroup (H1inv N (A := tors M n)) :=
  (selmer n hc₂).comap (H1inv N (A := tors M n)).subtype

variable {N hc hc₂}
variable (γ : ((v : V) → H1 (H v) (M' v)) →+ ((w : W') → H1 (H₂ w) (M₂ w)))
  (hsq : ∀ h, lamN n N hc₂ (resInv N h) = γ (lamG n hc h))

include hsq in
lemma res_selmer_mem (s : selmer n hc) : resInv N (s : H1 G (tors M n)) ∈ selInv n N hc₂ := by
  change resH N (s : H1 G (tors M n)) ∈ selmer n hc₂
  rw [mem_selmer]
  intro w
  have h0 : lamG n hc (s : H1 G (tors M n)) = 0 := funext fun v => (mem_selmer n hc _).1 s.2 v
  have h1 := congrFun (hsq s) w
  rw [h0, map_zero] at h1
  exact h1

/-- **The control map** `s : Sel⁽ⁿ⁾(G) → Sel⁽ⁿ⁾(N)^{G/N}` (for `G = G_{K_n}`, `N = G_{K_∞}`). -/
def ctrl : selmer n hc →+ selInv n N hc₂ :=
  ((resInv N).comp (selmer n hc).subtype).codRestrict _ (res_selmer_mem n γ hsq)

/-- **Control theorem, cokernel side**: if restriction `H¹(G, M[n]) → H¹(N, M[n])^{G/N}` is onto
(`H²(G/N, M[n]^N) = 0`, true for `G/N ≅ ℤ_p`), then
`#coker(Sel⁽ⁿ⁾(G) → Sel⁽ⁿ⁾(N)^{G/N}) ≤ #ker γ`, the kernel of the local restriction. -/
theorem control_cokernel (hβ : Function.Surjective (resInv N (A := tors M n))) [Finite γ.ker] :
    Nat.card (selInv n N hc₂ ⧸ (ctrl n γ hsq).range) ≤ Nat.card γ.ker :=
  snake_coker_le_ker (selmer n hc).subtype (selInv n N hc₂).subtype (ctrl n γ hsq) (resInv N)
    (lamG n hc) (lamN n N hc₂) γ (fun _ => rfl) hsq
    (fun h h0 => ⟨⟨h, (mem_selmer n hc h).2 fun v => congrFun h0 v⟩, rfl⟩)
    (fun s' => funext fun w => (mem_selmer n hc₂ _).1 s'.2 w)
    Subtype.val_injective hβ

/-- **Control theorem, kernel side** (generic): `ker s` injects into `ker (H¹(G) → H¹(N))`. -/
theorem control_kernel_le [Finite (resH N (A := tors M n)).ker] :
    Nat.card (ctrl n γ hsq).ker ≤ Nat.card (resH N (A := tors M n)).ker := by
  have hmem : ∀ s : (ctrl n γ hsq).ker,
      ((s.1 : selmer n hc) : H1 G (tors M n)) ∈ (resH N (A := tors M n)).ker := by
    intro s
    have h0 : ctrl n γ hsq s.1 = 0 := (AddMonoidHom.mem_ker (f := ctrl n γ hsq)).1 s.2
    have h := congrArg
      (fun t : selInv n N hc₂ => ((t : H1inv N (A := tors M n)) : H1 N (tors M n))) h0
    exact (AddMonoidHom.mem_ker (f := resH N (A := tors M n))).2 h
  exact Nat.card_le_card_of_injective (fun s => (⟨_, hmem s⟩ : (resH N (A := tors M n)).ker))
    (fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun t : (resH N (A := tors M n)).ker => (t : H1 G (tors M n))) h)))

end Control

/-! ### The control theorem for `E` over a `ℤ_p`-layer -/

section ECControlFull

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)]
variable {m : ℕ} (N : Subgroup (absoluteGaloisGroup K)) [N.Normal]
variable {W' : Type*} {H₂ : W' → Type*} [∀ w, Group (H₂ w)] [∀ w, TopologicalSpace (H₂ w)]
  {M₂ : W' → Type*} [∀ w, AddCommGroup (M₂ w)] [∀ w, DistribMulAction (H₂ w) (M₂ w)]
  {φ₂ : ∀ w, H₂ w →* N} {u₂ : ∀ w, Ebar W →+ M₂ w} (hc₂ : ∀ w, Compat (φ₂ w) (u₂ w))

/-- **Mazur's control theorem for `Sel⁽ᵐ⁾(E/K_n) → Sel⁽ᵐ⁾(E/K_∞)^{Γ_n}`**, both sides:
the kernel has at most `m²` elements (unconditional, uniform in the layer), and the cokernel is at
most the local kernel `#ker γ`, given `H²(Γ_n, ·) = 0` (surjectivity of the middle restriction). -/
theorem ec_control [CharZero K] (hm : m ≠ 0) (γt : absoluteGaloisGroup K ⧸ N)
    (hγt : Dense (Subgroup.zpowers γt : Set (absoluteGaloisGroup K ⧸ N)))
    (γ : ((v : V) → H1 (absoluteGaloisGroup (Lv v)) (EbarL W (Lv v))) →+
      ((w : W') → H1 (H₂ w) (M₂ w)))
    (hsq : ∀ h, lamN m N hc₂ (resInv N h) = γ (lamG m (fun v => locCompat W (Lv v)) h))
    (hβ : Function.Surjective (resInv N (A := tors (Ebar W) m))) [Finite γ.ker] :
    Nat.card (ctrl m γ hsq).ker ≤ m ^ 2 ∧
      Nat.card (selInv m N hc₂ ⧸ (ctrl m γ hsq).range) ≤ Nat.card γ.ker := by
  haveI : NeZero m := ⟨hm⟩
  haveI : Finite (inv N (tors (Ebar W) m)) := Subtype.finite
  haveI := finite_ker_resH N (A := tors (Ebar W) m) γt hγt
  exact ⟨(control_kernel_le m γ hsq).trans (ec_control_kernel W hm N γt hγt),
    control_cokernel m γ hsq hβ⟩

end ECControlFull

/-! ## `H²(Γ, ·) = 0` for a split `ℤ_p`-extension: restriction onto the invariants is surjective

For `G = N ⋊ C` (topologically) with `C` topologically generated by `g₀` and `C ↠ ℤ/P` sending
`g₀ ↦ 1`, and `A` finite-exponent with `g₀^P` acting trivially and `∑_{i<P} g₀^i = 0` on `A`
(true for `A = E[p^k]`, `C ≅ ℤ_p`, see `norm_vanish`), every `G/N`-invariant class in `H¹(N, A)`
is a restriction: `Z(n c) := z(n) + n • W(c)` with `W(g₀^k) = ∑_{i<k} g₀^i a`. -/

section Split

variable {G} [IsTopologicalGroup G]
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A] [DiscreteAction G A]

/-- `x ↦ h x • f x` is locally constant for `h` continuous and `f` locally constant. -/
lemma lc_smul {X : Type*} [TopologicalSpace X] (h : X → G) (hh : Continuous h) (f : X → A)
    (hf : IsLocallyConstant f) : IsLocallyConstant (fun x => h x • f x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x₀
  obtain ⟨U₁, hU₁, hx₁, h₁⟩ := (IsLocallyConstant.iff_exists_open f).1 hf x₀
  obtain ⟨U₂, hU₂, hx₂, h₂⟩ :=
    (IsLocallyConstant.iff_exists_open _).1 (DiscreteAction.lc (G := G) (f x₀)) (h x₀)
  refine ⟨U₁ ∩ h ⁻¹' U₂, hU₁.inter (hU₂.preimage hh), ⟨hx₁, hx₂⟩, fun x hx => ?_⟩
  change h x • f x = h x₀ • f x₀
  rw [h₁ x hx.1]
  exact h₂ (h x) hx.2

/-- partial sums `s_k = ∑_{i<k} g^i • a`. -/
def psum (g : G) (a : A) : ℕ → A
  | 0 => 0
  | k + 1 => psum g a k + (g ^ k) • a

lemma psum_add (g : G) (a : A) (k l : ℕ) : psum g a (k + l) = psum g a k + (g ^ k) • psum g a l := by
  induction l with
  | zero => simp [psum]
  | succ l ih =>
    rw [← add_assoc, psum, ih, psum, smul_add, ← mul_smul, ← pow_add, add_assoc]

lemma psum_eq_sum (g : G) (a : A) (k : ℕ) : psum g a k = ∑ i ∈ Finset.range k, (g ^ i) • a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psum, ih, Finset.sum_range_succ]

variable {P : ℕ}

lemma pow_trivial_mul (g : G) (hper : ∀ x : A, (g ^ P) • x = x) (q : ℕ) (x : A) :
    (g ^ (P * q)) • x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, mul_smul, hper, ih]

lemma pow_mod_act (g : G) (hper : ∀ x : A, (g ^ P) • x = x) (k : ℕ) (x : A) :
    (g ^ k) • x = (g ^ (k % P)) • x := by
  conv_lhs => rw [← Nat.mod_add_div k P, pow_add, mul_smul, pow_trivial_mul g hper]

lemma psum_mod (g : G) (a : A) (hper : ∀ x : A, (g ^ P) • x = x) (hP0 : psum g a P = 0)
    (k : ℕ) : psum g a k = psum g a (k % P) := by
  have h : ∀ q r, psum g a (r + P * q) = psum g a r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, psum_add, ih, hP0, smul_zero, add_zero]
  conv_lhs => rw [← Nat.mod_add_div k P]
  exact h _ _

/-- the norm condition holds for any `A` of exponent `e` once `g^Q` is trivial: `P = Q * e`. -/
theorem norm_vanish (g : G) {Q e : ℕ} (hQ : ∀ x : A, (g ^ Q) • x = x) (he : ∀ x : A, e • x = 0)
    (x : A) : psum g x (Q * e) = 0 := by
  have h : ∀ j, psum g x (Q * j) = j • psum g x Q := by
    intro j
    induction j with
    | zero => simp [psum]
    | succ j ih => rw [Nat.mul_succ, psum_add, ih, pow_trivial_mul g hQ, succ_nsmul]
  rw [h, he]

variable (N : Subgroup G) [N.Normal] (C : Subgroup G)

/-- a topological semidirect decomposition `G = N ⋊ C`. -/
structure SplitData where
  pN : G → N
  pC : G → C
  cont_pN : Continuous pN
  cont_pC : Continuous pC
  fac : ∀ g, ((pN g : G) * (pC g : G)) = g
  disj : ∀ x : G, x ∈ N → x ∈ C → x = 1

/-- `C` is topologically cyclic, generated by `g₀`, with a locally constant `χ : C → ℤ/P`,
`χ(g₀) = 1` (for `C ≅ ℤ_p`: reduction mod `P = p^J`). -/
structure CycData (P : ℕ) where
  g₀ : C
  dense : Dense (Subgroup.zpowers g₀ : Set C)
  χ : C → ZMod P
  χ_lc : IsLocallyConstant χ
  χ_mul : ∀ c c', χ (c * c') = χ c + χ c'
  χ_g₀ : χ g₀ = 1

variable {N C}

lemma SplitData.unique (sd : SplitData N C) (n₁ n₂ : N) (c₁ c₂ : C)
    (h : (n₁ : G) * c₁ = n₂ * c₂) : n₁ = n₂ ∧ c₁ = c₂ := by
  have e : (n₂ : G)⁻¹ * n₁ = c₂ * (c₁ : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have h1 : (n₂ : G)⁻¹ * n₁ = 1 :=
    sd.disj _ (N.mul_mem (N.inv_mem n₂.2) n₁.2) (e ▸ C.mul_mem c₂.2 (C.inv_mem c₁.2))
  have hn : n₁ = n₂ := Subtype.ext (by
    have := congrArg (fun t => (n₂ : G) * t) h1
    simpa using this)
  refine ⟨hn, Subtype.ext ?_⟩
  rw [hn] at h
  exact (mul_left_cancel h)

lemma SplitData.p_mul (sd : SplitData N C) (n : N) (c : C) :
    sd.pN ((n : G) * c) = n ∧ sd.pC ((n : G) * c) = c :=
  sd.unique _ _ _ _ (sd.fac _)

variable (cd : CycData C P) [NeZero P]

/-- the exponent `v(c) = χ(c) mod P` as a natural number. -/
def CycData.v (c : C) : ℕ := (cd.χ c).val

lemma CycData.χ_one : cd.χ 1 = 0 := by
  have h := cd.χ_mul 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

variable (hper : ∀ x : A, ((cd.g₀ : G) ^ P) • x = x)

include hper in
/-- every `c ∈ C` acts on `A` as `g₀^{v(c)}`. -/
theorem CycData.act_eq (c : C) (x : A) : (c : G) • x = ((cd.g₀ : G) ^ cd.v c) • x := by
  -- the property is closed under products and inverses, holds at `g₀`, and is closed
  have hmul : ∀ c c' : C, (∀ x : A, (c : G) • x = ((cd.g₀ : G) ^ cd.v c) • x) →
      (∀ x : A, (c' : G) • x = ((cd.g₀ : G) ^ cd.v c') • x) →
      ∀ x : A, ((c * c' : C) : G) • x = ((cd.g₀ : G) ^ cd.v (c * c')) • x := by
    intro c c' hc hc' x
    rw [Subgroup.coe_mul, mul_smul, hc', hc, ← mul_smul, ← pow_add, CycData.v, CycData.v,
      CycData.v, cd.χ_mul, ZMod.val_add, ← pow_mod_act _ hper]
  have hinv : ∀ c : C, (∀ x : A, (c : G) • x = ((cd.g₀ : G) ^ cd.v c) • x) →
      ∀ x : A, ((c⁻¹ : C) : G) • x = ((cd.g₀ : G) ^ cd.v c⁻¹) • x := by
    intro c hc x
    apply (smul_left_cancel_iff ((cd.g₀ : G) ^ cd.v c)).1
    rw [← hc, ← mul_smul, Subgroup.coe_inv, mul_inv_cancel, one_smul, ← mul_smul, ← pow_add,
      pow_mod_act _ hper]
    have h0 : (cd.v c + cd.v c⁻¹) % P = 0 := by
      rw [CycData.v, CycData.v, ← ZMod.val_add, ← cd.χ_mul, mul_inv_cancel, cd.χ_one, ZMod.val_zero]
    rw [h0, pow_zero, one_smul]
  have hg : ∀ x : A, (cd.g₀ : G) • x = ((cd.g₀ : G) ^ cd.v cd.g₀) • x := by
    intro x
    by_cases hP : P = 1
    · subst hP
      have h1 := hper x
      rw [pow_one] at h1
      have hv0 : cd.v cd.g₀ = 0 := by
        unfold CycData.v
        rw [Subsingleton.elim (cd.χ cd.g₀) 0, ZMod.val_zero]
      rw [h1, hv0, pow_zero, one_smul]
    · haveI : Fact (1 < P) := ⟨by have := NeZero.ne P; omega⟩
      rw [CycData.v, cd.χ_g₀, ZMod.val_one, pow_one]
  have hz : ∀ k : ℤ, ∀ x : A, ((cd.g₀ ^ k : C) : G) • x = ((cd.g₀ : G) ^ cd.v (cd.g₀ ^ k)) • x := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro x
      rw [zpow_zero, CycData.v, cd.χ_one, ZMod.val_zero, pow_zero, Subgroup.coe_one]
    | succ i ih =>
      rw [zpow_add_one]
      exact hmul _ _ ih hg
    | pred i ih =>
      rw [zpow_sub_one]
      exact hmul _ _ ih (hinv _ hg)
  -- density
  have hS : (Subgroup.zpowers cd.g₀ : Set C) ⊆
      {c : C | (c : G) • x - ((cd.g₀ : G) ^ cd.v c) • x = 0} := by
    rintro c ⟨k, rfl⟩
    exact sub_eq_zero.mpr (hz k x)
  have hlc : IsLocallyConstant (fun c : C => (c : G) • x - ((cd.g₀ : G) ^ cd.v c) • x) :=
    ((DiscreteAction.lc (G := G) x).comp_continuous continuous_subtype_val).comp₂
      (cd.χ_lc.comp fun t => ((cd.g₀ : G) ^ t.val) • x) (· - ·)
  have hcl := closure_minimal hS (hlc.isClosed_fiber 0)
  rw [cd.dense.closure_eq] at hcl
  exact sub_eq_zero.mp (hcl (Set.mem_univ c))

variable (a : A) (hsum : psum (cd.g₀ : G) a P = 0)

/-- the cocycle `W : C → A`, `W(c) = s_{v(c)}`. -/
def CycData.W (c : C) : A := psum (cd.g₀ : G) a (cd.v c)

include hper hsum in
lemma CycData.W_mul (c c' : C) :
    cd.W a (c * c') = cd.W a c + (c : G) • cd.W a c' := by
  rw [CycData.W, CycData.W, CycData.W, cd.act_eq hper, CycData.v, cd.χ_mul, ZMod.val_add,
    ← psum_mod _ _ hper hsum, psum_add]
  rfl

lemma CycData.W_one : cd.W a 1 = 0 := by
  rw [CycData.W, CycData.v, cd.χ_one, ZMod.val_zero]
  rfl

lemma CycData.W_lc : IsLocallyConstant (cd.W a) :=
  cd.χ_lc.comp fun t => psum (cd.g₀ : G) a t.val

include hsum in
lemma CycData.W_g₀ : cd.W a cd.g₀ = a := by
  by_cases hP : P = 1
  · subst hP
    rw [CycData.W, CycData.v, Subsingleton.elim (cd.χ cd.g₀) 0, ZMod.val_zero]
    have h := hsum
    simp only [psum, pow_zero, one_smul, zero_add] at h
    exact h.symm
  · haveI : Fact (1 < P) := ⟨by have := NeZero.ne P; omega⟩
    rw [CycData.W, CycData.v, cd.χ_g₀, ZMod.val_one, psum, psum, zero_add, pow_zero, one_smul]

/-! ### The compatibility `Φ(c)` and the extension to `G = N ⋊ C` -/

variable (N) in
/-- `Φ(c)`: `c • z(c⁻¹ m c) = z(m) + m • W(c) - W(c)` for all `m ∈ N`. -/
def Phi (z : Z1 N A) (c : C) : Prop :=
  ∀ m : N, (c : G) • (z : N → A) (conjN N c m) = (z : N → A) m + (m : G) • cd.W a c - cd.W a c

include hper hsum in
lemma Phi_mul (z : Z1 N A) (c c' : C) (hc : Phi N cd a z c) (hc' : Phi N cd a z c') :
    Phi N cd a z (c * c') := by
  intro m
  have e : conjN N ((c * c' : C) : G) m = conjN N c' (conjN N c m) := Subtype.ext (by
    simp only [conjN, Subgroup.coe_mul]; group)
  rw [e, Subgroup.coe_mul, mul_smul, hc' (conjN N c m), smul_sub, smul_add, hc m,
    ← subgroup_smul_def N (conjN N (c : G) m) (cd.W a c'), key_conj, cd.W_mul hper a hsum, smul_add,
    subgroup_smul_def]
  abel

include hper hsum in
lemma Phi_inv (z : Z1 N A) (c : C) (hc : Phi N cd a z c) : Phi N cd a z c⁻¹ := by
  intro m
  let m' : N := ⟨(c : G) * m * (c : G)⁻¹, by
    have := ‹N.Normal›.conj_mem (m : G) m.2 c
    exact this⟩
  have e1 : conjN N ((c⁻¹ : C) : G) m = m' := Subtype.ext (by
    simp only [conjN, Subgroup.coe_inv, inv_inv, m'])
  have e2 : conjN N (c : G) m' = m := Subtype.ext (by simp only [conjN, m']; group)
  have hW : cd.W a c⁻¹ = -(((c⁻¹ : C) : G) • cd.W a c) := by
    have h := cd.W_mul hper a hsum c⁻¹ c
    rw [inv_mul_cancel, cd.W_one] at h
    rw [eq_neg_iff_add_eq_zero]
    exact h.symm
  have h := hc m'
  rw [e2] at h
  have h2 := congrArg (fun y => ((c⁻¹ : C) : G) • y) h
  simp only [smul_sub, smul_add] at h2
  rw [Subgroup.coe_inv, inv_smul_smul] at h2
  have e3 : (c : G)⁻¹ • ((m' : G) • cd.W a c) = (m : G) • ((c : G)⁻¹ • cd.W a c) := by
    rw [smul_smul, smul_smul]
    congr 1
    simp only [m']
    group
  rw [e3] at h2
  rw [e1, hW, Subgroup.coe_inv, smul_neg]
  -- h2 : z m = c⁻¹ • z m' + m • (c⁻¹ • W c) - c⁻¹ • W c
  have : (c : G)⁻¹ • (z : N → A) m' =
      (z : N → A) m - (m : G) • ((c : G)⁻¹ • cd.W a c) + (c : G)⁻¹ • cd.W a c := by
    rw [h2]; abel
  rw [this]
  abel

lemma Phi_one (z : Z1 N A) : Phi N cd a z 1 := by
  intro m
  have e : conjN N ((1 : C) : G) m = m := Subtype.ext (by simp [conjN])
  rw [e, cd.W_one, Subgroup.coe_one, one_smul, smul_zero, sub_zero, add_zero]

include hper hsum in
/-- **`Φ` holds on all of `C`**: true at `g₀`, closed under products and inverses, and closed
under limits (both sides are locally constant in `c`), and `⟨g₀⟩` is dense in `C`. -/
theorem Phi_all (z : Z1 N A) (hg : Phi N cd a z cd.g₀) (c : C) : Phi N cd a z c := by
  have hz : ∀ k : ℤ, Phi N cd a z (cd.g₀ ^ k) := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero]; exact Phi_one cd a z
    | succ i ih => rw [zpow_add_one]; exact Phi_mul cd hper a hsum z _ _ ih hg
    | pred i ih =>
      rw [zpow_sub_one]; exact Phi_mul cd hper a hsum z _ _ ih (Phi_inv cd hper a hsum z _ hg)
  intro m
  have hcont : Continuous (fun c : C => conjN N (c : G) m) :=
    Continuous.subtype_mk ((continuous_subtype_val.inv.mul continuous_const).mul
      continuous_subtype_val) _
  let f : C → A := fun c => ((cd.g₀ : G) ^ cd.v c) • (z : N → A) (conjN N c m) -
    ((z : N → A) m + (m : G) • cd.W a c - cd.W a c)
  have hlc : IsLocallyConstant f :=
    (cd.χ_lc.comp₂ ((Z1.lc N z).comp_continuous hcont)
      (fun t y => ((cd.g₀ : G) ^ t.val) • y)).comp₂
      ((cd.W_lc a).comp fun y => (z : N → A) m + (m : G) • y - y) (· - ·)
  have hf : ∀ c, f c = (c : G) • (z : N → A) (conjN N c m) -
      ((z : N → A) m + (m : G) • cd.W a c - cd.W a c) := fun c => by
    simp only [f]; rw [cd.act_eq hper]
  have hS : (Subgroup.zpowers cd.g₀ : Set C) ⊆ {c | f c = 0} := by
    rintro c ⟨k, rfl⟩
    rw [Set.mem_setOf_eq, hf, sub_eq_zero]
    exact hz k m
  have hcl := closure_minimal hS (hlc.isClosed_fiber 0)
  rw [cd.dense.closure_eq] at hcl
  have h0 := hcl (Set.mem_univ c)
  rw [Set.mem_setOf_eq, hf, sub_eq_zero] at h0
  exact h0

/-- the extension `Z(g) = z(pN g) + pN g • W(pC g)`. -/
def extZ (sd : SplitData N C) (z : Z1 N A) (g : G) : A :=
  (z : N → A) (sd.pN g) + ((sd.pN g : N) : G) • cd.W a (sd.pC g)

lemma extZ_lc (sd : SplitData N C) (z : Z1 N A) : IsLocallyConstant (extZ cd a sd z) :=
  ((Z1.lc N z).comp_continuous sd.cont_pN).comp₂
    (lc_smul (fun g => ((sd.pN g : N) : G)) (continuous_subtype_val.comp sd.cont_pN) _
      ((cd.W_lc a).comp_continuous sd.cont_pC)) (· + ·)

include hper hsum in
lemma extZ_crossed (sd : SplitData N C) (z : Z1 N A) (hΦ : ∀ c, Phi N cd a z c) (g h : G) :
    extZ cd a sd z (g * h) = extZ cd a sd z g + g • extZ cd a sd z h := by
  set n := sd.pN g with hn
  set c := sd.pC g with hc
  set n' := sd.pN h with hn'
  set c' := sd.pC h with hc'
  let m' : N := ⟨(c : G) * n' * (c : G)⁻¹, ‹N.Normal›.conj_mem (n' : G) n'.2 c⟩
  have hg : g = (n : G) * c := (sd.fac g).symm
  have hh : h = (n' : G) * c' := (sd.fac h).symm
  have key : g * h = ((n * m' : N) : G) * ((c * c' : C) : G) := by
    rw [hg, hh]
    simp only [Subgroup.coe_mul, m']
    group
  obtain ⟨h1, h2⟩ := sd.p_mul (n * m') (c * c')
  rw [← key] at h1 h2
  have hconj : conjN N (c : G) m' = n' := Subtype.ext (by simp only [conjN, m']; group)
  have hΦc : (c : G) • (z : N → A) n' = (z : N → A) m' + (m' : G) • cd.W a c - cd.W a c := by
    have := hΦ c m'
    rwa [hconj] at this
  have e1 : (m' : G) * c = (c : G) * n' := by simp only [m']; group
  unfold extZ
  rw [h1, h2, ← hn, ← hn', ← hc, ← hc', Z1.crossed N z, subgroup_smul_def, cd.W_mul hper a hsum,
    hg]
  simp only [Subgroup.coe_mul, smul_add, mul_smul]
  rw [hΦc, smul_sub, smul_add, smul_smul (m' : G) (c : G), e1, mul_smul]
  simp only [mul_smul]
  try abel

lemma extZ_restrict (sd : SplitData N C) (z : Z1 N A) (m : N) :
    extZ cd a sd z (m : G) = (z : N → A) m := by
  have h := sd.p_mul m 1
  rw [Subgroup.coe_one, mul_one] at h
  unfold extZ
  rw [h.1, h.2, cd.W_one, smul_zero, add_zero]

include hper in
/-- **`H²(Γ, ·) = 0` in the split case**: for `G = N ⋊ C` with `C` topologically cyclic of
"`ℤ_p`-type" (`CycData`), and `A` on which `g₀^P` is trivial and `∑_{i<P} g₀^i` vanishes, the
restriction `H¹(G, A) → H¹(N, A)^{G/N}` is **onto**. -/
theorem resInv_surjective_split (sd : SplitData N C)
    (hsumAll : ∀ x : A, psum (cd.g₀ : G) x P = 0) :
    Function.Surjective (resInv N (A := A)) := by
  rintro ⟨ξ, hξ⟩
  obtain ⟨z, rfl⟩ := H1.mk_surjective N A ξ
  have hinv : conjH N (cd.g₀ : G) (H1.mk N A z) = H1.mk N A z := hξ (cd.g₀ : G)
  rw [conjH_mk, ← sub_eq_zero, ← map_sub, H1.mk_eq_zero] at hinv
  obtain ⟨a, ha⟩ := hinv
  have hsum := hsumAll a
  have hg : Phi N cd a z cd.g₀ := by
    intro m
    have h := ha m
    change (cd.g₀ : G) • (z : N → A) (conjN N cd.g₀ m) - (z : N → A) m = (m : G) • a - a at h
    rw [cd.W_g₀ a hsum, sub_eq_iff_eq_add] at *
    rw [h]
    abel
  have hΦ := Phi_all cd hper a hsum z hg
  let Zc : Z1 G A := ⟨extZ cd a sd z, (mem_Z1 G A _).2
    ⟨extZ_lc cd a sd z, extZ_crossed cd hper a hsum sd z hΦ⟩⟩
  refine ⟨H1.mk G A Zc, Subtype.ext ?_⟩
  change resH N (H1.mk G A Zc) = H1.mk N A z
  unfold resH
  rw [H1pair_mk]
  congr 1
  apply Subtype.ext
  funext m
  exact extZ_restrict cd a sd z m

end Split

/-! ### The control theorem for `E` with `H²` discharged in the split case -/

section ECSplit

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)]
variable {m : ℕ} (N C : Subgroup (absoluteGaloisGroup K)) [N.Normal]
variable {W' : Type*} {H₂ : W' → Type*} [∀ w, Group (H₂ w)] [∀ w, TopologicalSpace (H₂ w)]
  {M₂ : W' → Type*} [∀ w, AddCommGroup (M₂ w)] [∀ w, DistribMulAction (H₂ w) (M₂ w)]
  {φ₂ : ∀ w, H₂ w →* N} {u₂ : ∀ w, Ebar W →+ M₂ w} (hc₂ : ∀ w, Compat (φ₂ w) (u₂ w))

/-- **Mazur's control theorem for `E` over a split `ℤ_p`-layer, `H²` proved**: with
`G_{K} = N ⋊ C`, `C` topologically cyclic of `ℤ_p`-type (reduction `χ` mod `Q·m`) and `g₀^Q`
trivial on `E[m]`: `#ker ≤ m²` and `#coker ≤ #ker γ` (the local kernel). -/
theorem ec_control_split [CharZero K] (hm : m ≠ 0) (γt : absoluteGaloisGroup K ⧸ N)
    (hγt : Dense (Subgroup.zpowers γt : Set (absoluteGaloisGroup K ⧸ N)))
    (sd : SplitData N C) {Q : ℕ} (cd : CycData C (Q * m)) [NeZero (Q * m)]
    (hQ : ∀ x : tors (Ebar W) m, ((cd.g₀ : absoluteGaloisGroup K) ^ Q) • x = x)
    (γ : ((v : V) → H1 (absoluteGaloisGroup (Lv v)) (EbarL W (Lv v))) →+
      ((w : W') → H1 (H₂ w) (M₂ w)))
    (hsq : ∀ h, lamN m N hc₂ (resInv N h) = γ (lamG m (fun v => locCompat W (Lv v)) h))
    [Finite γ.ker] :
    Nat.card (ctrl m γ hsq).ker ≤ m ^ 2 ∧
      Nat.card (selInv m N hc₂ ⧸ (ctrl m γ hsq).range) ≤ Nat.card γ.ker := by
  have hexp : ∀ x : tors (Ebar W) m, m • x = 0 := fun x => Subtype.ext ((mem_tors m _).1 x.2)
  have hper : ∀ x : tors (Ebar W) m, ((cd.g₀ : absoluteGaloisGroup K) ^ (Q * m)) • x = x :=
    fun x => pow_trivial_mul (P := Q) _ hQ m x
  have hβ := resInv_surjective_split cd hper sd (fun x => norm_vanish _ hQ hexp x)
  exact ec_control W Lv N hc₂ hm γt hγt γ hsq hβ

end ECSplit

/-! ## Projectivity of `ℤ_p`: every `ℤ_p`-quotient of a profinite group splits

`G` compact, every `σ ≠ 1` avoided by an open normal subgroup, `κ : G → ℤ_p` a continuous
surjective homomorphism with kernel `N`. Then `G = N ⋊ C` with `C = closure⟨g₀⟩ ≅ ℤ_p`, where `g₀` is a
pro-`p` lift of `1` (found by compactness), and `C` carries the `CycData` for every `p^J`. -/

section Splitting

open Topology

variable {G} [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable {p : ℕ} [hp : Fact p.Prime]
variable (κ : G → ℤ_[p]) (hκc : Continuous κ) (hκm : ∀ g h, κ (g * h) = κ g + κ h)

include hκm in
lemma κ_one : κ 1 = 0 := by
  have h := hκm 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

include hκm in
lemma κ_inv (g : G) : κ g⁻¹ = -κ g := by
  have h := hκm g⁻¹ g
  rw [inv_mul_cancel, κ_one κ hκm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

include hκm in
lemma κ_pow (g : G) (n : ℕ) : κ (g ^ n) = n * κ g := by
  induction n with
  | zero => rw [pow_zero, κ_one κ hκm]; simp
  | succ n ih => rw [pow_succ, hκm, ih]; push_cast; ring

include hκm in
lemma κ_zpow (g : G) (k : ℤ) : κ (g ^ k) = k * κ g := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, κ_one κ hκm]; simp
  | succ i ih => rw [zpow_add_one, hκm, ih]; push_cast; ring
  | pred i ih => rw [zpow_sub_one, hκm, ih, κ_inv κ hκm]; push_cast; ring

/-- reduction mod `p^n` on `ℤ_p` is locally constant. -/
lemma lc_toZModPow (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x₀
  have hr : ((p : ℝ) ^ (-(n : ℤ))) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨Metric.closedBall x₀ ((p : ℝ) ^ (-(n : ℤ))),
    IsUltrametricDist.isOpen_closedBall x₀ hr, Metric.mem_closedBall_self (by positivity), ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x₀) n).1 hy
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  exact hmem

/-- the pro-`p` condition at one open normal subgroup. -/
def Sset (U : OpenNormalSubgroup G) : Set G :=
  {g | κ g = 1 ∧ g ^ (p ^ (U : Subgroup G).index) ∈ (U : Subgroup G)}

include hκc in
lemma Sset_closed (U : OpenNormalSubgroup G) : IsClosed (Sset (p := p) κ U) :=
  (isClosed_singleton.preimage hκc).inter
    (U.toOpenSubgroup.isClosed.preimage (continuous_pow _))

lemma index_ne_zero (U : OpenNormalSubgroup G) : (U : Subgroup G).index ≠ 0 := by
  haveI := Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
  exact Subgroup.index_ne_zero_of_finite

/-- if `g^{p^N} ∈ U` then already `g^{p^{[G:U]}} ∈ U`. -/
lemma pow_index_of_pow (U : OpenNormalSubgroup G) (g : G) (N : ℕ)
    (h : g ^ (p ^ N) ∈ (U : Subgroup G)) : g ^ (p ^ (U : Subgroup G).index) ∈ (U : Subgroup G) := by
  have hN : orderOf (g : G ⧸ (U : Subgroup G)) ∣ p ^ N := by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact h
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow hp.out).1 hN
  have hdvd : orderOf (g : G ⧸ (U : Subgroup G)) ∣ (U : Subgroup G).index := by
    rw [Subgroup.index]
    exact orderOf_dvd_natCard _
  have hjle : j ≤ (U : Subgroup G).index := by
    rw [hjo] at hdvd
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (index_ne_zero U)) hdvd
    have h2 := Nat.lt_pow_self (n := j) hp.out.one_lt
    omega
  have h3 : orderOf (g : G ⧸ (U : Subgroup G)) ∣ p ^ (U : Subgroup G).index := by
    rw [hjo]; exact Nat.pow_dvd_pow p hjle
  rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h3
  exact h3

variable (hκs : Function.Surjective κ)

include hκm hκs in
/-- `S_U ≠ ∅`: take `g₁^e u` with `e ≡ 1 mod p^(a+v)`, `e ≡ 0` mod the prime-to-`p` part of the
order of `g₁` in `G/U`, and `u ∈ U` correcting `κ` (since `[G:U] • ℤ_p ⊆ κ(U)`). -/
lemma Sset_nonempty (U : OpenNormalSubgroup G) : (Sset (p := p) κ U).Nonempty := by
  obtain ⟨g₁, hg₁⟩ := hκs 1
  set n := (U : Subgroup G).index with hn
  have hn0 : n ≠ 0 := index_ne_zero U
  set o := orderOf (g₁ : G ⧸ (U : Subgroup G)) with ho
  have ho0 : o ≠ 0 := by
    haveI := Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    exact (orderOf_pos _).ne'
  obtain ⟨a, b, hb, hob⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho0 p hp.out.ne_one
  obtain ⟨v, j, hj, hnj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.out.ne_one
  have hcop : Nat.Coprime (p ^ (a + v)) b :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hb)
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder hcop 1 0
  -- `1 - e = p^(a+v) t`
  have hdiv : ((p ^ (a + v) : ℕ) : ℤ) ∣ (1 : ℤ) - e := by
    have := Nat.modEq_iff_dvd.1 he1
    simpa using this
  obtain ⟨t, ht⟩ := hdiv
  -- `j` is a unit in `ℤ_p`
  have hju : IsUnit (j : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hj))
  obtain ⟨uj, huj⟩ := hju
  let y : ℤ_[p] := (uj⁻¹ : ℤ_[p]ˣ) * ((p : ℤ_[p]) ^ a * t)
  obtain ⟨gy, hgy⟩ := hκs y
  have h2 : ((1 : ℤ_[p]) - e) = (p : ℤ_[p]) ^ (a + v) * t := by
    have := congrArg (fun z : ℤ => (z : ℤ_[p])) ht
    push_cast at this
    exact this
  have hyn : (n : ℤ_[p]) * y = 1 - e := by
    rw [h2, hnj, Nat.cast_mul, Nat.cast_pow, ← huj]
    simp only [y]
    rw [mul_assoc, Units.mul_inv_cancel_left, pow_add]
    ring
  have hu : gy ^ n ∈ (U : Subgroup G) := Subgroup.pow_index_mem _ gy
  refine ⟨g₁ ^ e * gy ^ n, ?_, ?_⟩
  · rw [hκm, κ_pow κ hκm, κ_pow κ hκm, hg₁, hgy, hyn]
    ring
  · apply pow_index_of_pow U _ (a + n)
    have hu' : ((gy ^ n : G) : G ⧸ (U : Subgroup G)) = 1 := (QuotientGroup.eq_one_iff _).2 hu
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul, hu', mul_one,
      QuotientGroup.mk_pow, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ← ho, hob]
    have hbe : b ∣ e := Nat.modEq_zero_iff_dvd.1 he0
    rw [mul_comm e]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_add_right a n)) hbe

include hκc hκm hκs in
/-- **A pro-`p` lift of the generator**: `g₀` with `κ g₀ = 1` and `g₀^{p^{[G:U]}} ∈ U` for every
open normal subgroup `U` (compactness of `G`). -/
theorem exists_prop_lift : ∃ g₀ : G, κ g₀ = 1 ∧
    ∀ U : OpenNormalSubgroup G, g₀ ^ (p ^ (U : Subgroup G).index) ∈ (U : Subgroup G) := by
  haveI : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := by
        change (⊤ : Subgroup G).Normal
        infer_instance }⟩
  have hdir : Directed (· ⊇ ·) (Sset (p := p) κ) := by
    intro U V
    refine ⟨U ⊓ V, ?_, ?_⟩
    · rintro g ⟨h1, h2⟩
      exact ⟨h1, pow_index_of_pow U g _ ((inf_le_left : U ⊓ V ≤ U) h2)⟩
    · rintro g ⟨h1, h2⟩
      exact ⟨h1, pow_index_of_pow V g _ ((inf_le_right : U ⊓ V ≤ V) h2)⟩
  obtain ⟨g₀, hg₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (Sset (p := p) κ) hdir (Sset_nonempty κ hκm hκs) (fun U => (Sset_closed κ hκc U).isCompact)
    (Sset_closed κ hκc)
  rw [Set.mem_iInter] at hg₀
  obtain ⟨U₀⟩ := ‹Nonempty (OpenNormalSubgroup G)›
  exact ⟨g₀, (hg₀ U₀).1, fun U => (hg₀ U).2⟩

variable (hsep : ∀ x : G, x ≠ 1 → ∃ U : OpenNormalSubgroup G, x ∉ (U : Subgroup G))
variable (g₀ : G) (hg₀1 : κ g₀ = 1)
  (hg₀p : ∀ U : OpenNormalSubgroup G, g₀ ^ (p ^ (U : Subgroup G).index) ∈ (U : Subgroup G))

/-- `C = closure ⟨g₀⟩`. -/
def Csub : Subgroup G := (Subgroup.zpowers g₀).topologicalClosure

/-- the open normal subgroup `κ⁻¹(p^n ℤ_p)`. -/
def kerMod (n : ℕ) : OpenNormalSubgroup G where
  carrier := {g | PadicInt.toZModPow n (κ g) = 0}
  mul_mem' := fun {a b} ha hb => by
    show PadicInt.toZModPow n (κ (a * b)) = 0
    rw [hκm, map_add, show PadicInt.toZModPow n (κ a) = 0 from ha,
      show PadicInt.toZModPow n (κ b) = 0 from hb, add_zero]
  one_mem' := by show PadicInt.toZModPow n (κ 1) = 0; rw [κ_one κ hκm, map_zero]
  inv_mem' := fun {a} ha => by
    show PadicInt.toZModPow n (κ a⁻¹) = 0
    rw [κ_inv κ hκm, map_neg, show PadicInt.toZModPow n (κ a) = 0 from ha, neg_zero]
  isOpen' := by
    have := (lc_toZModPow (p := p) n).comp_continuous hκc
    exact this.isOpen_fiber 0
  isNormal' := ⟨fun a ha g => by
    show PadicInt.toZModPow n (κ (g * a * g⁻¹)) = 0
    have ha' : PadicInt.toZModPow n (κ a) = 0 := ha
    rw [hκm, hκm, κ_inv κ hκm, map_add, map_add, map_neg, ha']
    ring⟩

include hκc hκm hsep hg₀1 hg₀p in
/-- **`C ∩ N = 1`**. -/
theorem Csub_disj (c : G) (hc : c ∈ Csub g₀) (hκ0 : κ c = 0) : c = 1 := by
  by_contra hne
  obtain ⟨U, hU⟩ := hsep c hne
  set n := (U : Subgroup G).index
  let U' : OpenNormalSubgroup G := U ⊓ kerMod κ hκc hκm n
  have hopen : IsOpen {x : G | c⁻¹ * x ∈ (U' : Subgroup G)} :=
    U'.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  have hcl : c ∈ closure (Subgroup.zpowers g₀ : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hc
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hcl _ hopen (by
    show c⁻¹ * c ∈ (U' : Subgroup G); rw [inv_mul_cancel]; exact one_mem _)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx2
  have hx1' : c⁻¹ * g₀ ^ k ∈ U' := hx1
  have hU'U : c⁻¹ * g₀ ^ k ∈ U := (inf_le_left : U' ≤ U) hx1'
  have hU'K : c⁻¹ * g₀ ^ k ∈ kerMod κ hκc hκm n := (inf_le_right : U' ≤ kerMod κ hκc hκm n) hx1'
  change PadicInt.toZModPow n (κ (c⁻¹ * g₀ ^ k)) = 0 at hU'K
  rw [hκm, κ_inv κ hκm, hκ0, neg_zero, zero_add, κ_zpow κ hκm, hg₀1, mul_one, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hU'K
  obtain ⟨q, hq⟩ := hU'K
  have hgk : g₀ ^ k ∈ (U : Subgroup G) := by
    rw [hq, zpow_mul]
    refine Subgroup.zpow_mem _ ?_ q
    rw [zpow_natCast]
    exact hg₀p U
  have hU'U' : c⁻¹ * g₀ ^ k ∈ (U : Subgroup G) := hU'U
  apply hU
  have : c = g₀ ^ k * (c⁻¹ * g₀ ^ k)⁻¹ := by group
  rw [this]
  exact mul_mem hgk (inv_mem hU'U')

lemma Csub_closed : IsClosed (Csub g₀ : Set G) := Subgroup.isClosed_topologicalClosure _

instance Csub_compact : CompactSpace (Csub g₀) :=
  isCompact_iff_compactSpace.mp (Csub_closed g₀).isCompact

include hκc hκm hg₀1 in
lemma Csub_surj : Function.Surjective (fun c : Csub g₀ => κ c) := by
  have hcomp : IsCompact (Set.range (fun c : Csub g₀ => κ c)) :=
    isCompact_range (hκc.comp continuous_subtype_val)
  have hsub : Set.range (Int.cast : ℤ → ℤ_[p]) ⊆ Set.range (fun c : Csub g₀ => κ c) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨g₀ ^ k, Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers g₀ k)⟩, ?_⟩
    change κ (g₀ ^ k) = k
    rw [κ_zpow κ hκm, hg₀1, mul_one]
  have hcl := closure_minimal hsub hcomp.isClosed
  rw [PadicInt.denseRange_intCast.closure_eq] at hcl
  intro x
  exact hcl (Set.mem_univ x)

include hκc hκm hsep hg₀1 hg₀p in
lemma Csub_inj : Function.Injective (fun c : Csub g₀ => κ c) := by
  intro c c' h
  have h0 : κ ((c : G)⁻¹ * c') = 0 := by
    rw [hκm, κ_inv κ hκm]
    change -κ c + κ c' = 0
    rw [show κ (c : G) = κ (c' : G) from h, neg_add_cancel]
  have := Csub_disj κ hκc hκm hsep g₀ hg₀1 hg₀p _ (mul_mem (inv_mem c.2) c'.2) h0
  exact Subtype.ext (inv_mul_eq_one.mp this)

/-- `κ|_C : C ≃ₜ ℤ_p`. -/
noncomputable def Chomeo : Csub g₀ ≃ₜ ℤ_[p] :=
  (hκc.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun c : Csub g₀ => κ c)
      ⟨Csub_inj κ hκc hκm hsep g₀ hg₀1 hg₀p, Csub_surj κ hκc hκm g₀ hg₀1⟩)

lemma Chomeo_apply (c : Csub g₀) : Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p c = κ c := rfl

variable (N : Subgroup G) (hN : ∀ x, x ∈ N ↔ κ x = 0)

include hN in
/-- **The splitting** `G = N ⋊ C`. -/
noncomputable def splitOfZp : SplitData N (Csub g₀) where
  pC g := (Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p).symm (κ g)
  pN g := ⟨g * (((Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p).symm (κ g) : Csub g₀) : G)⁻¹, (hN _).2 (by
    rw [hκm, κ_inv κ hκm]
    have := (Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p).apply_symm_apply (κ g)
    rw [Chomeo_apply] at this
    rw [this, add_neg_cancel])⟩
  cont_pC := (Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p).symm.continuous.comp hκc
  cont_pN := Continuous.subtype_mk (continuous_id.mul
    (continuous_subtype_val.comp ((Chomeo κ hκc hκm hsep g₀ hg₀1 hg₀p).symm.continuous.comp
      hκc)).inv) _
  fac g := inv_mul_cancel_right g _
  disj x hxN hxC := Csub_disj κ hκc hκm hsep g₀ hg₀1 hg₀p x hxC ((hN x).1 hxN)

/-- `g₀` as an element of `C`. -/
def g₀C : Csub g₀ :=
  ⟨g₀, (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g₀) : g₀ ∈ Csub g₀)⟩

lemma Csub_dense : Dense (Subgroup.zpowers (g₀C g₀) : Set (Csub g₀)) := by
  intro c
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hsub : (Subgroup.zpowers g₀ : Set G) ⊆
      Subtype.val '' (Subgroup.zpowers (g₀C g₀) : Set (Csub g₀)) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine ⟨g₀C g₀ ^ k, Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩, ?_⟩
    show ((g₀C g₀ ^ k : Csub g₀) : G) = g₀ ^ k
    rw [SubgroupClass.coe_zpow]
    rfl
  apply closure_mono hsub
  rw [← Subgroup.topologicalClosure_coe]
  exact (c.2 : (c : G) ∈ Csub g₀)

/-- **`C` is of `ℤ_p`-type**: reduction mod `p^J` of `κ`. -/
noncomputable def cycOfZp (J : ℕ) : CycData (Csub g₀) (p ^ J) where
  g₀ := g₀C g₀
  dense := Csub_dense g₀
  χ c := PadicInt.toZModPow J (κ c)
  χ_lc := (lc_toZModPow J).comp_continuous (hκc.comp continuous_subtype_val)
  χ_mul c c' := by
    change PadicInt.toZModPow J (κ ((c : G) * c')) = _
    rw [hκm, map_add]
  χ_g₀ := by
    change PadicInt.toZModPow J (κ g₀) = 1
    rw [hg₀1, map_one]

/-- `G/N` is topologically generated by the image of `g₀`. -/
lemma quot_dense [N.Normal] (sd : SplitData N (Csub g₀)) :
    Dense (Subgroup.zpowers ((g₀ : G) : G ⧸ N) : Set (G ⧸ N)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hg : (g : G ⧸ N) = ((sd.pC g : G) : G ⧸ N) := by
      conv_lhs => rw [← sd.fac g]
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (sd.pN g).2, one_mul]
    rw [hg]
    have hc : (sd.pC g : G) ∈ closure (Subgroup.zpowers g₀ : Set G) := by
      rw [← Subgroup.topologicalClosure_coe]; exact (sd.pC g).2
    have := image_closure_subset_closure_image (QuotientGroup.continuous_mk (N := N))
      (Set.mem_image_of_mem _ hc)
    refine closure_mono ?_ this
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact Subgroup.mem_zpowers_iff.2 ⟨k, by rw [QuotientGroup.mk_zpow]⟩

end Splitting

/-! ### Mazur's control theorem for `E` over a `ℤ_p`-extension, splitting proved -/

section ECZp

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)]
variable {p : ℕ} [Fact p.Prime] {k : ℕ} (N : Subgroup (absoluteGaloisGroup K)) [N.Normal]
variable {W' : Type*} {H₂ : W' → Type*} [∀ w, Group (H₂ w)] [∀ w, TopologicalSpace (H₂ w)]
  {M₂ : W' → Type*} [∀ w, AddCommGroup (M₂ w)] [∀ w, DistribMulAction (H₂ w) (M₂ w)]
  {φ₂ : ∀ w, H₂ w →* N} {u₂ : ∀ w, Ebar W →+ M₂ w} (hc₂ : ∀ w, Compat (φ₂ w) (u₂ w))

/-- the kernel of the Galois action on a finite discrete module, as an open normal subgroup. -/
def actKer {Gq : Type*} [Group Gq] [TopologicalSpace Gq] {A : Type*} [AddCommGroup A]
    [DistribMulAction Gq A] [DiscreteAction Gq A] [Finite A] : OpenNormalSubgroup Gq where
  carrier := {σ | ∀ x : A, σ • x = x}
  mul_mem' := fun {a b} ha hb x => by rw [mul_smul, hb, ha]
  one_mem' := fun x => one_smul _ x
  inv_mem' := fun {a} ha x => by rw [inv_smul_eq_iff, ha]
  isOpen' := by
    have : {σ : Gq | ∀ x : A, σ • x = x} = ⋂ x : A, {σ | σ • x = x} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun x => (DiscreteAction.lc (G := Gq) x).isOpen_fiber x
  isNormal' := ⟨fun a ha g x => by
    show (g * a * g⁻¹) • x = x
    rw [mul_smul, mul_smul, ha, smul_inv_smul]⟩

/-- **Mazur's control theorem for `Sel^{p^k}(E/K_n) → Sel^{p^k}(E/K_∞)^Γ`** over any `ℤ_p`-extension
(`κ : G_K ↠ ℤ_p` with kernel `N`), for `E` over a field of characteristic `0`:
`#ker ≤ p^{2k}` and `#coker ≤ #ker γ` (local kernel). `H²(Γ,·) = 0` and the splitting are proved;
`hsep` is the profinite separation property of `G_K`. -/
theorem ec_control_Zp [CharZero K] [CompactSpace (absoluteGaloisGroup K)]
    [T2Space (absoluteGaloisGroup K)]
    (hsep : ∀ x : absoluteGaloisGroup K, x ≠ 1 →
      ∃ U : OpenNormalSubgroup (absoluteGaloisGroup K), x ∉ (U : Subgroup (absoluteGaloisGroup K)))
    (κ : absoluteGaloisGroup K → ℤ_[p]) (hκc : Continuous κ) (hκm : ∀ g h, κ (g * h) = κ g + κ h)
    (hκs : Function.Surjective κ) (hN : ∀ x, x ∈ N ↔ κ x = 0)
    (γ : ((v : V) → H1 (absoluteGaloisGroup (Lv v)) (EbarL W (Lv v))) →+
      ((w : W') → H1 (H₂ w) (M₂ w)))
    (hsq : ∀ h, lamN (p ^ k) N hc₂ (resInv N h) =
      γ (lamG (p ^ k) (fun v => locCompat W (Lv v)) h))
    [Finite γ.ker] :
    Nat.card (ctrl (p ^ k) γ hsq).ker ≤ (p ^ k) ^ 2 ∧
      Nat.card (selInv (p ^ k) N hc₂ ⧸ (ctrl (p ^ k) γ hsq).range) ≤ Nat.card γ.ker := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨g₀, hg₀1, hg₀p⟩ := exists_prop_lift (p := p) κ hκc hκm hκs
  let sd := splitOfZp κ hκc hκm hsep g₀ hg₀1 hg₀p N hN
  haveI : NeZero (p ^ k) := ⟨hpk⟩
  let UA : OpenNormalSubgroup (absoluteGaloisGroup K) := actKer (A := tors (Ebar W) (p ^ k))
  set iA := (UA : Subgroup (absoluteGaloisGroup K)).index
  let cd := cycOfZp κ hκc hκm g₀ hg₀1 (iA + k)
  haveI : NeZero (p ^ (iA + k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hQ : ∀ x : tors (Ebar W) (p ^ k), ((cd.g₀ : absoluteGaloisGroup K) ^ (p ^ iA)) • x = x :=
    hg₀p UA
  have hexp : ∀ x : tors (Ebar W) (p ^ k), (p ^ k) • x = 0 :=
    fun x => Subtype.ext ((mem_tors (p ^ k) _).1 x.2)
  have hper : ∀ x : tors (Ebar W) (p ^ k),
      ((cd.g₀ : absoluteGaloisGroup K) ^ (p ^ (iA + k))) • x = x := by
    intro x
    have e := congrArg (fun n => (cd.g₀ : absoluteGaloisGroup K) ^ n) (pow_add p iA k)
    rw [e]
    exact pow_trivial_mul (P := p ^ iA) _ hQ (p ^ k) x
  have hsum : ∀ x : tors (Ebar W) (p ^ k),
      psum (cd.g₀ : absoluteGaloisGroup K) x (p ^ (iA + k)) = 0 := by
    intro x
    have e := congrArg (fun n => psum (cd.g₀ : absoluteGaloisGroup K) x n) (pow_add p iA k)
    rw [e]
    exact norm_vanish _ hQ hexp x
  have hβ := resInv_surjective_split cd hper sd hsum
  exact ec_control W Lv N hc₂ hpk ((g₀ : absoluteGaloisGroup K) : absoluteGaloisGroup K ⧸ N)
    (quot_dense g₀ N sd) γ hsq hβ

end ECZp

/-! ### `G_K` is profinite in the sense used above (characteristic `0`) -/

section GalProfinite

open Field

variable {K : Type*} [Field K]

instance absGal_compact [CharZero K] : CompactSpace (absoluteGaloisGroup K) :=
  inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))

instance absGal_t2 : T2Space (absoluteGaloisGroup K) :=
  krullTopology_t2 (K := K) (L := AlgebraicClosure K)

/-- every `σ ≠ 1` in `G_K` avoids an open normal subgroup. -/
theorem absGal_sep [CharZero K] (σ : absoluteGaloisGroup K) (hσ : σ ≠ 1) :
    ∃ U : OpenNormalSubgroup (absoluteGaloisGroup K), σ ∉ (U : Subgroup (absoluteGaloisGroup K)) := by
  have hne : ∃ x : AlgebraicClosure K, galEquiv σ x ≠ x := by
    by_contra h
    push_neg at h
    exact hσ (AlgEquiv.ext h)
  obtain ⟨x, hx⟩ := hne
  haveI := IntermediateField.adjoin.finiteDimensional (isIntegral_bar (K := K) x)
  let F := IntermediateField.adjoin K {x}
  let W : Set (absoluteGaloisGroup K) :=
    ((F.fixingSubgroup : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :
      Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hW : IsClopen W := ⟨IntermediateField.fixingSubgroup_isClosed F,
    IntermediateField.fixingSubgroup_isOpen F⟩
  have h1 : (1 : absoluteGaloisGroup K) ∈ W := F.fixingSubgroup.one_mem
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hW h1
  refine ⟨U, fun hσU => hx ?_⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hU hσU) x
    (IntermediateField.mem_adjoin_simple_self K x)

end GalProfinite

section ECZpGal

open WeierstrassCurve WeierstrassCurve.Affine Field

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {V : Type*} (Lv : V → Type*) [∀ v, Field (Lv v)] [∀ v, Algebra K (Lv v)]
variable {p : ℕ} [Fact p.Prime] {k : ℕ} (N : Subgroup (absoluteGaloisGroup K)) [N.Normal]
variable {W' : Type*} {H₂ : W' → Type*} [∀ w, Group (H₂ w)] [∀ w, TopologicalSpace (H₂ w)]
  {M₂ : W' → Type*} [∀ w, AddCommGroup (M₂ w)] [∀ w, DistribMulAction (H₂ w) (M₂ w)]
  {φ₂ : ∀ w, H₂ w →* N} {u₂ : ∀ w, Ebar W →+ M₂ w} (hc₂ : ∀ w, Compat (φ₂ w) (u₂ w))

/-- **Mazur's control theorem over a `ℤ_p`-extension, for `E` over a field of characteristic `0`**:
for `κ : G_K ↠ ℤ_p` (continuous, surjective homomorphism, kernel `N = G_{K_∞}`),
`#ker(Sel^{p^k}(E/K) → Sel^{p^k}(E/K_∞)^Γ) ≤ p^{2k}` and `#coker ≤ #ker γ`.
`H²(Γ, ·) = 0`, the splitting `G_K = N ⋊ ℤ_p`, and the profiniteness of `G_K` are all proved;
the one remaining input is finiteness of the local kernel `γ`. -/
theorem ec_control_Zp_galois [CharZero K]
    (κ : absoluteGaloisGroup K → ℤ_[p]) (hκc : Continuous κ) (hκm : ∀ g h, κ (g * h) = κ g + κ h)
    (hκs : Function.Surjective κ) (hN : ∀ x, x ∈ N ↔ κ x = 0)
    (γ : ((v : V) → H1 (absoluteGaloisGroup (Lv v)) (EbarL W (Lv v))) →+
      ((w : W') → H1 (H₂ w) (M₂ w)))
    (hsq : ∀ h, lamN (p ^ k) N hc₂ (resInv N h) =
      γ (lamG (p ^ k) (fun v => locCompat W (Lv v)) h))
    [Finite γ.ker] :
    Nat.card (ctrl (p ^ k) γ hsq).ker ≤ (p ^ k) ^ 2 ∧
      Nat.card (selInv (p ^ k) N hc₂ ⧸ (ctrl (p ^ k) γ hsq).range) ≤ Nat.card γ.ker :=
  ec_control_Zp W Lv N hc₂ absGal_sep κ hκc hκm hκs hN γ hsq

end ECZpGal

/-! ## The local kernel: reduction to finite coefficients and the points defect

At one place, with `H = G_{L_v}` and `N' = G_{L_{∞,w}} ⊴ H` (`H/N'` topologically cyclic) and a
divisible discrete module `B` (`= E(L̄_v)`), the local kernel
`ker(H¹(H, B)[n] → H¹(N', B))` has at most `#ker(H¹(H, B[n]) → H¹(N', B[n])) · #Q` elements, where
`Q = (n B)^{N'} / (res (n B)^H + n B^{N'})` is the **points defect**
(`= E(L_{∞,w}) / (E(L_v) + n E(L_{∞,w}))` for `B = E(L̄)`). The first factor is `≤ #B[n]^{N'} ≤ n²`. -/

section LocalSnake

variable {G} [IsTopologicalGroup G]

instance DiscreteAction.sub (S : Subgroup G) {A : Type*} [AddCommGroup A] [DistribMulAction G A]
    [DiscreteAction G A] : DiscreteAction S A where
  lc a := (DiscreteAction.lc (G := G) a).comp_continuous continuous_subtype_val

/-- fibre counting: if equal values of `f` force differences into `T`, then `#X ≤ #T · #Q`. -/
lemma card_le_of_fibers {X Y Q : Type*} [AddCommGroup X] [AddCommGroup Y] (j : X →+ Y)
    (hj : Function.Injective j) (T : AddSubgroup Y) [Finite T] [Finite Q] (f : X → Q)
    (hf : ∀ x y, f x = f y → j x - j y ∈ T) : Nat.card X ≤ Nat.card T * Nat.card Q := by
  classical
  let r : Q → X := fun q => if h : ∃ x, f x = q then h.choose else 0
  have hr : ∀ x, f (r (f x)) = f x := fun x => by
    have h : ∃ x', f x' = f x := ⟨x, rfl⟩
    simp only [r, dif_pos h]
    exact h.choose_spec
  let g : X → T × Q := fun x => (⟨j x - j (r (f x)), hf _ _ (hr x).symm⟩, f x)
  have hg : Function.Injective g := by
    intro x y h
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact hj (sub_left_injective h1)
  calc Nat.card X ≤ Nat.card (T × Q) := Nat.card_le_card_of_injective g hg
    _ = Nat.card T * Nat.card Q := Nat.card_prod _ _

variable {B : Type*} [AddCommGroup B] [DistribMulAction G B] [DiscreteAction G B] (n : ℕ)

/-- an `n`-torsion class of a divisible module lifts to `H¹(·, B[n])` (Kummer). -/
lemma tors_lift (hdiv : ∀ b : B, ∃ b', n • b' = b) (x : H1 G B) (hx : n • x = 0) :
    ∃ ξ : H1 G (tors B n), H1map (torsIncl G B n) ξ = x := by
  have hbij : Function.Bijective (rangeIncl G B n) :=
    ⟨Subtype.val_injective, fun m => ⟨⟨m, hdiv m⟩, rfl⟩⟩
  have h0 : H1map (mulN G B n) x = 0 := by
    apply H1map_injective (rangeIncl G B n) hbij
    rw [nsmul_H1_eq n, hx, map_zero]
  exact (exact_H1B (kummer_shortExact n) _).1 h0

variable (N' : Subgroup G) [N'.Normal]

/-- restriction of points `(nB)^H → (nB)^{N'}`. -/
def resPts : inv G (mulRange B n) →+ inv N' (mulRange B n) :=
  invPair (AddMonoidHom.id _) (compatSub N' (A := mulRange B n))

/-- `res (nB)^H + n B^{N'}` inside `(nB)^{N'}`. -/
def defectSub : AddSubgroup (inv N' (mulRange B n)) :=
  (resPts n N').range ⊔ (invMap (mulN N' B n)).range

/-- **the points defect** `Q = (nB)^{N'} / (res (nB)^H + n B^{N'})`. -/
abbrev ptsDefect := inv N' (mulRange B n) ⧸ defectSub (B := B) n N'

/-- the local kernel `{x ∈ H¹(H, B) | n x = 0, res x = 0}`. -/
def locKer : AddSubgroup (H1 G B) := tors (H1 G B) n ⊓ (resH N' (A := B)).ker

lemma res_incl_comm (ξ : H1 G (tors B n)) :
    H1map (torsIncl N' B n) (resH N' (A := tors B n) ξ) =
      resH N' (A := B) (H1map (torsIncl G B n) ξ) :=
  H1map_H1pair (compatSub N' (A := tors B n)) (compatSub N' (A := B)) (fun _ => rfl) ξ

lemma res_delta (u : inv G (mulRange B n)) :
    resH N' (A := tors B n) (delta (kummer_shortExact (G := G) n) u) =
      delta (kummer_shortExact (G := N') n) (resPts n N' u) :=
  delta_natural (kummer_shortExact n) (kummer_shortExact n) (compatSub N' (A := tors B n))
    (compatSub N' (A := B)) (compatSub N' (A := mulRange B n)) (fun _ => rfl) (fun _ => rfl) u

/-- **The local snake bound** `#locKer ≤ #ker(H¹(H, B[n]) → H¹(N', B[n])) · #Q`. -/
theorem local_snake (hdiv : ∀ b : B, ∃ b', n • b' = b)
    [Finite (resH N' (A := tors B n)).ker] [Finite (ptsDefect (B := B) n N')] :
    Nat.card (locKer (B := B) n N') ≤
      Nat.card (resH N' (A := tors B n)).ker * Nat.card (ptsDefect (B := B) n N') := by
  classical
  -- the lift `ξ` and the top-level Kummer point `c`
  have hlift : ∀ x : locKer (B := B) n N', ∃ ξ : H1 G (tors B n),
      H1map (torsIncl G B n) ξ = (x : H1 G B) := fun x =>
    tors_lift (G := G) n hdiv (x : H1 G B) ((mem_tors n _).1 (AddSubgroup.mem_inf.1 x.2).1)
  choose ξ hξ using hlift
  have hres : ∀ x : locKer (B := B) n N',
      H1map (torsIncl N' B n) (resH N' (A := tors B n) (ξ x)) = 0 := fun x => by
    rw [res_incl_comm, hξ]
    exact (AddMonoidHom.mem_ker).1 (AddSubgroup.mem_inf.1 x.2).2
  have hc : ∀ x : locKer (B := B) n N', ∃ c : inv N' (mulRange B n),
      delta (kummer_shortExact (G := N') n) c = resH N' (A := tors B n) (ξ x) := fun x =>
    (exact_H1A (kummer_shortExact (G := N') n) _).1 (hres x)
  choose c hc using hc
  let T : AddSubgroup (H1 G B) :=
    (resH N' (A := tors B n)).ker.map (H1map (torsIncl G B n))
  haveI : Finite T := by
    refine Finite.of_surjective
      (fun k : (resH N' (A := tors B n)).ker =>
        (⟨H1map (torsIncl G B n) k, AddSubgroup.mem_map_of_mem _ k.2⟩ : T)) ?_
    rintro ⟨y, k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  have hT : Nat.card T ≤ Nat.card (resH N' (A := tors B n)).ker := by
    refine Nat.card_le_card_of_surjective
      (fun k : (resH N' (A := tors B n)).ker =>
        (⟨H1map (torsIncl G B n) k, AddSubgroup.mem_map_of_mem _ k.2⟩ : T)) ?_
    rintro ⟨y, k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  have hfib : ∀ x y : locKer (B := B) n N',
      ((c x : inv N' (mulRange B n)) : ptsDefect (B := B) n N') = (c y : ptsDefect (B := B) n N') →
      (x : H1 G B) - (y : H1 G B) ∈ T := by
    intro x y hxy
    rw [QuotientAddGroup.eq_iff_sub_mem] at hxy
    obtain ⟨s1, ⟨u, hu⟩, s2, ⟨e, he⟩, hs⟩ := AddSubgroup.mem_sup.1 hxy
    -- δ(c x) - δ(c y) = res(δ u)
    have hd : resH N' (A := tors B n) (ξ x - ξ y - delta (kummer_shortExact (G := G) n) u) = 0 := by
      rw [map_sub, map_sub, ← hc x, ← hc y, res_delta, ← map_sub, ← hs, ← hu, ← he, map_add,
        (exact_C (kummer_shortExact (G := N') n) _).2 ⟨e, rfl⟩, add_zero, sub_self]
    refine ⟨ξ x - ξ y - delta (kummer_shortExact (G := G) n) u, hd, ?_⟩
    rw [map_sub, map_sub, hξ, hξ, (exact_H1A (kummer_shortExact (G := G) n) _).2 ⟨u, rfl⟩,
      sub_zero]
  calc Nat.card (locKer (B := B) n N')
      ≤ Nat.card T * Nat.card (ptsDefect (B := B) n N') :=
        card_le_of_fibers (locKer (B := B) n N').subtype Subtype.val_injective T
          (fun x => ((c x : inv N' (mulRange B n)) : ptsDefect (B := B) n N')) hfib
    _ ≤ Nat.card (resH N' (A := tors B n)).ker * Nat.card (ptsDefect (B := B) n N') :=
        Nat.mul_le_mul_right _ hT

end LocalSnake

/-! ### The local kernel for `E` at a place: `≤ m² · #(points defect)` -/

section ECLocal

open WeierstrassCurve WeierstrassCurve.Affine Field TauCeti.Isogeny

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {L : Type*} [Field L] [Algebra K L]

lemma natCast_ne_zero_bar [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    ((m : ℤ) : AlgebraicClosure L) ≠ 0 := by
  rw [Int.cast_natCast, ← map_natCast (algebraMap K (AlgebraicClosure L))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hm)

/-- `E(L̄)` is `m`-divisible (`m ≠ 0`, characteristic `0`). -/
theorem ebarL_divisible [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    ∀ P : EbarL W L, ∃ Q, m • Q = P := by
  intro P
  obtain ⟨Q, hQ⟩ := points_divisible (W⁄(AlgebraicClosure L)) (natCast_ne_zero_bar (K := K) (L := L) hm) P
  exact ⟨Q, by rw [← natCast_zsmul]; exact hQ⟩

/-- `#E(L̄)[m] = m²`. -/
theorem card_torsL [CharZero K] {m : ℕ} (hm : m ≠ 0) : Nat.card (tors (EbarL W L) m) = m ^ 2 := by
  have h := natCast_ne_zero_bar (K := K) (L := L) hm
  have hψ := psiFunctionField_ne_zero (W⁄(AlgebraicClosure L)) h
  haveI := (isSeparable_mulByIntIsogeny_iff (W⁄(AlgebraicClosure L)) hψ).2 h
  haveI := (W⁄(AlgebraicClosure L)).isIntegrallyClosed_coordinateRing
  have key : ∀ P : EbarL W L, (mulByIntIsogeny (W⁄(AlgebraicClosure L)) hψ).toPointHom P =
      (m : ℤ) • P := fun P => by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap,
      Hom.id_pointMap]
  have hset : ((tors (EbarL W L) m : AddSubgroup (EbarL W L)) : Set (EbarL W L)) =
      {P | (mulByIntIsogeny (W⁄(AlgebraicClosure L)) hψ).toPointHom P = 0} := by
    ext P
    simp only [SetLike.mem_coe, mem_tors, Set.mem_setOf_eq, key, natCast_zsmul]
  have hc := (mulByIntIsogeny (W⁄(AlgebraicClosure L)) hψ).ncard_fiber_toPointHom_eq_degree 0
  rw [degree_mulByIntIsogeny, Int.natAbs_natCast, ← hset] at hc
  rw [← hc, ← Nat.card_coe_set_eq]
  rfl

instance finite_torsL [CharZero K] {m : ℕ} [NeZero m] : Finite (tors (EbarL W L) m) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_torsL W (NeZero.ne m)]
    exact pow_ne_zero 2 (NeZero.ne m))

/-- **The local kernel at a place, for `E`.** For `N' ⊴ G_L` with `G_L/N'` topologically cyclic
(the decomposition group of a `ℤ_p`-extension at `w | v`), the local kernel
`ker(H¹(L, E)[m] → H¹(L_{∞,w}, E))` has at most `m² · #Q` elements, `Q` the points defect
`E(L_{∞,w}) / (E(L) + m E(L_{∞,w}))`. -/
theorem ec_local_kernel [CharZero K] {m : ℕ} (hm : m ≠ 0) (N' : Subgroup (absoluteGaloisGroup L))
    [N'.Normal] (γt : absoluteGaloisGroup L ⧸ N')
    (hγt : Dense (Subgroup.zpowers γt : Set (absoluteGaloisGroup L ⧸ N')))
    [Finite (ptsDefect (B := EbarL W L) m N')] :
    Nat.card (locKer (B := EbarL W L) m N') ≤ m ^ 2 * Nat.card (ptsDefect (B := EbarL W L) m N') := by
  haveI : NeZero m := ⟨hm⟩
  haveI : Finite (inv N' (tors (EbarL W L) m)) := Subtype.finite
  haveI := finite_ker_resH N' (A := tors (EbarL W L) m) γt hγt
  have hb : Nat.card (resH N' (A := tors (EbarL W L) m)).ker ≤ m ^ 2 :=
    calc Nat.card (resH N' (A := tors (EbarL W L) m)).ker
        ≤ Nat.card (inv N' (tors (EbarL W L) m)) := card_ker_resH_le N' γt hγt
      _ ≤ Nat.card (tors (EbarL W L) m) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = m ^ 2 := card_torsL W hm
  exact (local_snake m N' (ebarL_divisible W hm)).trans (Nat.mul_le_mul_right _ hb)

end ECLocal

end OAI.Selmer

#print axioms OAI.Selmer.card_le_of_fibers
#print axioms OAI.Selmer.tors_lift
#print axioms OAI.Selmer.local_snake
#print axioms OAI.Selmer.card_torsL
#print axioms OAI.Selmer.ec_local_kernel
