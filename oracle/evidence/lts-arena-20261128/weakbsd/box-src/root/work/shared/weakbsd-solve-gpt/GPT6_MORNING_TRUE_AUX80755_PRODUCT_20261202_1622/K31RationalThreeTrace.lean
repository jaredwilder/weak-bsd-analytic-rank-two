import K31TwistModel
import QuadraticTrace
/-! Genuine rational point trace in the ACTUAL K31 quadratic field. This is the field of the newly proven auxiliary rank-zero E80755 and the actual isomorphic quadratic twist of E2605. No assumption of the global Gross–Zagier–Kolyvagin descent.
Odd-primary rational point quotients inject into the quadratic-field
quotients, with no assertion about rank over the quadratic field. -/
namespace GPT6ActualAuxProduct
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
open CrossCloseKummerFp CrossCloseDescent
local instance : Fact (∀ r : ℚ, r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
def conj31 : K31 ≃ₐ[ℚ] K31 :=
  AlgEquiv.ofRingEquiv (f := starRingAut) (by
    intro x
    change star (algebraMap ℚ K31 x)=algebraMap ℚ K31 x
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star])

theorem conj31_apply (x:K31) : conj31 x=star x := rfl
theorem conj31_involutive (x:K31) : conj31 (conj31 x)=x := by
  simp [conj31_apply]

variable (E : Affine ℚ)
abbrev A31 := (E.baseChange ℚ).Point
abbrev B31 := (E.baseChange K31).Point

def emb31 : A31 E →+ B31 E := Point.baseChange (W':=E) ℚ K31
def conjPoint31 : B31 E →+ B31 E := Point.map (W':=E) conj31.toAlgHom

theorem emb31_injective : Function.Injective (emb31 E) :=
  Point.map_injective (W':=E) (Algebra.ofId ℚ K31)

theorem conjPoint31_involutive (P:B31 E) : conjPoint31 E (conjPoint31 E P)=P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [conjPoint31,Point.map_some,AlgEquiv.coe_algHom,Point.some.injEq]
    exact ⟨conj31_involutive x,conj31_involutive y⟩

theorem conjPoint31_emb (P:A31 E) : conjPoint31 E (emb31 E P)=emb31 E P := by
  unfold conjPoint31 emb31
  rw [Point.map_baseChange]

theorem fixed_coordinate31 (x:K31) (hx:conj31 x=x) :
    algebraMap ℚ K31 x.re=x := by
  have hh := congrArg QuadraticAlgebra.im hx
  change -x.im=x.im at hh
  have hi : x.im=0 := by linarith
  apply QuadraticAlgebra.ext <;> simp [hi]

theorem fixed_point_lift31 (P:B31 E) (hP:conjPoint31 E P=P) :
    ∃ Q:A31 E, emb31 E Q=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    rw [conjPoint31,Point.map_some,Point.some.injEq] at hP
    have hx : algebraMap ℚ K31 x.re=x := fixed_coordinate31 x hP.1
    have hy : algebraMap ℚ K31 y.re=y := fixed_coordinate31 y hP.2
    have hn : (E.baseChange ℚ).Nonsingular x.re y.re := by
      apply (E.baseChange_nonsingular (Algebra.ofId ℚ K31).injective x.re y.re).mp
      change (E.baseChange K31).Nonsingular (algebraMap ℚ K31 x.re) (algebraMap ℚ K31 y.re)
      rwa [hx,hy]
    refine ⟨Point.some x.re y.re hn,?_⟩
    change Point.map (W':=E) (Algebra.ofId ℚ K31) (Point.some x.re y.re hn)=_
    rw [Point.map_some,Point.some.injEq]
    exact ⟨hx,hy⟩

theorem trace_fixed31 (P:B31 E) : conjPoint31 E (P+conjPoint31 E P)=P+conjPoint31 E P := by
  rw [map_add,conjPoint31_involutive,add_comm]

theorem trace_lift31 (P:B31 E) : ∃ Q:A31 E, emb31 E Q=P+conjPoint31 E P :=
  fixed_point_lift31 E _ (trace_fixed31 E P)

theorem rational_three_division_descends31 (P:A31 E) (Q:B31 E)
    (hQ:3 • Q=emb31 E P) : ∃ R:A31 E, 3 • R=P := by
  obtain ⟨T,hT⟩ := trace_lift31 E Q
  have htrace : 3 • T=2 • P := by
    apply emb31_injective E
    rw [map_nsmul,map_nsmul,hT,nsmul_add,hQ,← map_nsmul,hQ,conjPoint31_emb,two_nsmul]
  refine ⟨P-T,?_⟩
  rw [nsmul_sub,htrace]
  abel

abbrev mod31_3 (V : Type) [AddCommGroup V] :=
  V ⧸ (nsmulAddMonoidHom (α:=V) 3).range

def quotientEmb31 : mod31_3 (A31 E) →+ mod31_3 (B31 E) :=
  QuotientAddGroup.map _ _ (emb31 E) (by
    rintro x ⟨y,rfl⟩
    refine ⟨emb31 E y,?_⟩
    simp [map_nsmul])

theorem quotientEmb31_injective : Function.Injective (quotientEmb31 E) := by
  intro x y he
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective y
  change (quotientEmb31 E) (QuotientAddGroup.mk P) =
    (quotientEmb31 E) (QuotientAddGroup.mk Q) at he
  unfold quotientEmb31 at he
  rw [QuotientAddGroup.map_mk,QuotientAddGroup.map_mk,QuotientAddGroup.eq_iff_sub_mem] at he
  rw [← map_sub] at he
  obtain ⟨R,hR⟩ := he
  have hh : 3 • R=emb31 E (P-Q) := hR
  obtain ⟨T,hT⟩ := rational_three_division_descends31 E (P-Q) R hh
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨T,hT⟩

#print axioms fixed_point_lift31
#print axioms trace_lift31
#print axioms rational_three_division_descends31
#print axioms quotientEmb31_injective
end
end GPT6ActualAuxProduct
