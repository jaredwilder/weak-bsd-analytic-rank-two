import EllipticGalois
/-! Genuine Kummer injection of actual elliptic rational points into
actual group cohomology over a Galois extension. Division existence
over the chosen extension is explicit; no GZ or Kolyvagin assumption. -/
namespace CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseKummerFp
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  [DecidableEq k] [DecidableEq K] [IsGalois k K]
variable (E : Affine k)

theorem rationalClass_eq_iff (p : ℕ)
    (hdiv : ∀ P : fixed (K ≃ₐ[k] K) (E.baseChange K).Point,
      ∃ Q : (E.baseChange K).Point, p • Q = P.val)
    (P R : (E.baseChange k).Point) :
    fixedClass _ _ p hdiv (rationalFixedHom E P) =
      fixedClass _ _ p hdiv (rationalFixedHom E R) ↔
      P-R ∈ (nsmulAddMonoidHom (α:=(E.baseChange k).Point) p).range := by
  rw [fixedClass_eq_iff,← map_sub]
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨V,rfl⟩ := rationalFixed_surjective E U
    refine ⟨V,rationalFixed_injective (K:=K) E ?_⟩
    rw [nsmulAddMonoidHom_apply,map_nsmul]
    exact hU
  · rintro ⟨U,hU⟩
    refine ⟨rationalFixedHom E U,?_⟩
    rw [nsmulAddMonoidHom_apply,← map_nsmul]
    exact congrArg (rationalFixedHom (K:=K) E) hU

noncomputable def rationalClassHom (p : ℕ)
    (hdiv : ∀ P : fixed (K ≃ₐ[k] K) (E.baseChange K).Point,
      ∃ Q : (E.baseChange K).Point, p • Q = P.val) :
    (E.baseChange k).Point →+ H (K ≃ₐ[k] K) (E.baseChange K).Point p :=
  (fixedHom _ _ p hdiv).comp (rationalFixedHom E)

noncomputable def rationalKummer (p : ℕ)
    (hdiv : ∀ P : fixed (K ≃ₐ[k] K) (E.baseChange K).Point,
      ∃ Q : (E.baseChange K).Point, p • Q = P.val) :
    ((E.baseChange k).Point ⧸ (nsmulAddMonoidHom (α:=(E.baseChange k).Point) p).range) →+
      H (K ≃ₐ[k] K) (E.baseChange K).Point p :=
  QuotientAddGroup.lift _ (rationalClassHom E p hdiv) (by
    intro x hx
    change rationalClassHom E p hdiv x = 0
    rw [← (rationalClassHom E p hdiv).map_zero]
    change fixedClass _ _ p hdiv (rationalFixedHom E x) =
      fixedClass _ _ p hdiv (rationalFixedHom E 0)
    exact (rationalClass_eq_iff E p hdiv x 0).mpr (by simpa using hx))

theorem rationalKummer_injective (p : ℕ)
    (hdiv : ∀ P : fixed (K ≃ₐ[k] K) (E.baseChange K).Point,
      ∃ Q : (E.baseChange K).Point, p • Q = P.val) :
    Function.Injective (rationalKummer E p hdiv) := by
  intro x y he
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨R,rfl⟩ := QuotientAddGroup.mk_surjective y
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact (rationalClass_eq_iff E p hdiv P R).mp he

#print axioms rationalClass_eq_iff
#print axioms rationalKummer
#print axioms rationalKummer_injective
end CrossCloseElliptic
