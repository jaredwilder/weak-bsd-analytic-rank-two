-- MACHINE-GAP: attack door has no kernel (pool box 67428895 deleted, `attack --fearless` -> NO_KERNEL); SEL4 + I40 points_divisible (TauCeti isogeny cone, private overlay /root/c16_build) discharge hdiv; fired by hand with the overlay LEAN_PATH on box 67380529 (offense_probe has no LEAN_PATH option).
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

end OAI.Selmer

#print axioms points_divisible
#print axioms OAI.Selmer.ebar_divisible
#print axioms OAI.Selmer.ec_descent_sequence
#print axioms OAI.Selmer.kummer_EK_injective_charZero
