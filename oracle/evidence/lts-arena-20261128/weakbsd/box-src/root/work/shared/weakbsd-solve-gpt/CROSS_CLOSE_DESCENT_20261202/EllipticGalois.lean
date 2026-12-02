import KummerLift
import Mathlib.FieldTheory.Galois.Infinite
/-! Genuine coordinate-wise Galois action and descent for all affine
Weierstrass nonsingular point groups over any Galois extension. -/
namespace CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseKummerFp
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  [DecidableEq k] [DecidableEq K]
variable (E : Affine k)

noncomputable instance galoisAction :
    DistribMulAction (K ≃ₐ[k] K) (E.baseChange K).Point where
  smul g := Point.map (W':=E) g.toAlgHom
  one_smul P := by cases P <;> rfl
  mul_smul g h P := by cases P <;> rfl
  smul_zero g := map_zero (Point.map (W':=E) g.toAlgHom)
  smul_add g P Q := map_add (Point.map (W':=E) g.toAlgHom) P Q

theorem galois_smul_eq (g : K ≃ₐ[k] K) (P : (E.baseChange K).Point) :
    g • P = Point.map (W':=E) g.toAlgHom P := rfl

noncomputable def rationalFixedHom :
    (E.baseChange k).Point →+ fixed (K ≃ₐ[k] K) (E.baseChange K).Point where
  toFun P := ⟨Point.baseChange (W':=E) k K P,by
    intro g
    rw [galois_smul_eq,Point.map_baseChange]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P Q)

theorem rationalFixed_injective :
    Function.Injective (rationalFixedHom (K:=K) E) := by
  intro P Q h
  exact Point.map_injective (W':=E) (Algebra.ofId k K) (congrArg Subtype.val h)

theorem rationalFixed_surjective [IsGalois k K] :
    Function.Surjective (rationalFixedHom (K:=K) E) := by
  rintro ⟨P,hP⟩
  cases P with
  | zero =>
    exact ⟨0,Subtype.ext (map_zero _)⟩
  | some x y h =>
    have hxy (g : K ≃ₐ[k] K) : g x = x ∧ g y = y := by
      have hh := hP g
      rw [galois_smul_eq,Point.map_some] at hh
      exact Point.some.inj hh
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr
      (fun g => (hxy g).1)
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) y).mpr
      (fun g => (hxy g).2)
    have h0 : (E.baseChange k).Nonsingular a b := by
      apply (E.baseChange_nonsingular (Algebra.ofId k K).injective a b).mp
      change (E.baseChange K).Nonsingular (algebraMap k K a) (algebraMap k K b)
      rwa [ha,hb]
    refine ⟨Point.some a b h0,?_⟩
    apply Subtype.ext
    change Point.map (W':=E) (Algebra.ofId k K) (Point.some a b h0) = Point.some x y h
    rw [Point.map_some]
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨ha,hb⟩

noncomputable def rationalFixedEquiv [IsGalois k K] :
    (E.baseChange k).Point ≃+ fixed (K ≃ₐ[k] K) (E.baseChange K).Point :=
  AddEquiv.ofBijective (rationalFixedHom (K:=K) E)
    ⟨rationalFixed_injective E,rationalFixed_surjective E⟩

#print axioms rationalFixed_injective
#print axioms rationalFixed_surjective
#print axioms rationalFixedEquiv
end CrossCloseElliptic
