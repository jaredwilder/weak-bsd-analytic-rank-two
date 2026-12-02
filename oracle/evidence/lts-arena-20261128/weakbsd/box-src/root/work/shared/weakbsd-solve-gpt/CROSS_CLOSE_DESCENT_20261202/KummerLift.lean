import KummerFp
/-! Genuine injection of the fixed-point quotient into Mathlib H¹
of the p-torsion representation, when division points exist. -/
namespace CrossCloseKummerFp
open groupCohomology
variable (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]

theorem fixed_nsmul (p : ℕ) (Q : fixed G A) : p • Q.val ∈ fixed G A := by
  intro g
  rw [action_nsmul,Q.property g]

variable {G A}
theorem klass_add (p : ℕ) (Q R : A)
    (hQ : p • Q ∈ fixed G A) (hR : p • R ∈ fixed G A) :
    klass p (Q+R) (by rw [nsmul_add]; exact (fixed G A).add_mem hQ hR) =
      klass p Q hQ + klass p R hR := by
  let f := (H1π (Rep.ofDistribMulAction (ZMod p) G (torsion A p))).hom
  change f (cocycle p (Q+R) _) = f (cocycle p Q hQ) + f (cocycle p R hR)
  rw [← map_add]
  apply congrArg f
  apply cocycles₁_ext
  intro g
  apply Subtype.ext
  change g • (Q+R)-(Q+R) = (g • Q-Q)+(g • R-R)
  rw [smul_add]
  abel

variable (G A)
noncomputable def chooseLift (p : ℕ) (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val)
    (P : fixed G A) : A := (hdiv P).choose

theorem chooseLift_spec (p : ℕ) (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val)
    (P : fixed G A) : p • chooseLift G A p hdiv P = P.val := (hdiv P).choose_spec

noncomputable def fixedClass (p : ℕ)
    (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val) (P : fixed G A) : H G A p :=
  klass p (chooseLift G A p hdiv P) (by rw [chooseLift_spec]; exact P.property)

theorem fixedClass_eq_iff (p : ℕ)
    (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val) (P R : fixed G A) :
    fixedClass G A p hdiv P = fixedClass G A p hdiv R ↔
      P-R ∈ (nsmulAddMonoidHom (α:=fixed G A) p).range := by
  unfold fixedClass
  rw [klass_eq_iff,chooseLift_spec,chooseLift_spec]
  constructor
  · rintro ⟨U,hU,hp⟩
    exact ⟨⟨U,hU⟩,Subtype.ext hp⟩
  · rintro ⟨U,hU⟩
    exact ⟨U.val,U.property,congrArg Subtype.val hU⟩

noncomputable def fixedHom (p : ℕ)
    (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val) :
    fixed G A →+ H G A p where
  toFun := fixedClass G A p hdiv
  map_zero' := by
    have hz : p • (0:A) ∈ fixed G A := by simp
    have h : fixedClass G A p hdiv 0 = klass p (0:A) hz := by
      unfold fixedClass
      apply (klass_eq_iff _ _ _ _ _).mpr
      rw [chooseLift_spec,nsmul_zero]
      exact ⟨0,(fixed G A).zero_mem,by simp⟩
    rw [h]
    unfold klass
    have hc : cocycle p (0:A) hz = 0 := by
      apply cocycles₁_ext
      intro g
      apply Subtype.ext
      change g • (0:A)-0=0
      simp
    rw [hc,map_zero]
    rfl
  map_add' P R := by
    unfold fixedClass
    rw [← klass_add]
    apply (klass_eq_iff _ _ _ _ _).mpr
    rw [chooseLift_spec,nsmul_add,chooseLift_spec,chooseLift_spec]
    exact ⟨0,(fixed G A).zero_mem,by simp⟩

noncomputable def kummer (p : ℕ)
    (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val) :
    (fixed G A ⧸ (nsmulAddMonoidHom (α:=fixed G A) p).range) →+ H G A p :=
  QuotientAddGroup.lift _ (fixedHom G A p hdiv) (by
    intro x hx
    change fixedClass G A p hdiv x = 0
    rw [← (fixedHom G A p hdiv).map_zero]
    change fixedClass G A p hdiv x = fixedClass G A p hdiv 0
    apply (fixedClass_eq_iff G A p hdiv x 0).mpr
    simpa using hx)

theorem kummer_injective (p : ℕ)
    (hdiv : ∀ P : fixed G A, ∃ Q : A, p • Q = P.val) :
    Function.Injective (kummer G A p hdiv) := by
  intro x y he
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨R,rfl⟩ := QuotientAddGroup.mk_surjective y
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (fixedClass_eq_iff G A p hdiv P R).mp
  exact he

#print axioms klass_add
#print axioms fixedClass_eq_iff
#print axioms kummer
#print axioms kummer_injective
end CrossCloseKummerFp
