import CM71Selection
/-! Genuine rational point trace from the alternate Heegner field.
Odd-primary rational point quotients inject into the quadratic-field
quotients, with no assertion about rank over the quadratic field. -/
namespace CrossCloseMorning
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
open CrossCloseKummerFp CrossCloseDescent
local instance : Fact (∀ r : ℚ, r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K71 := Classical.decEq _
def conj71 : K71 ≃ₐ[ℚ] K71 :=
  AlgEquiv.ofRingEquiv (f := starRingAut) (by
    intro x
    change star (algebraMap ℚ K71 x)=algebraMap ℚ K71 x
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star])

theorem conj71_apply (x:K71) : conj71 x=star x := rfl
theorem conj71_involutive (x:K71) : conj71 (conj71 x)=x := by
  simp [conj71_apply]

variable (E : Affine ℚ)
abbrev A := (E.baseChange ℚ).Point
abbrev B := (E.baseChange K71).Point

def emb71 : A E →+ B E := Point.baseChange (W':=E) ℚ K71
def conjPoint : B E →+ B E := Point.map (W':=E) conj71.toAlgHom

theorem emb71_injective : Function.Injective (emb71 E) :=
  Point.map_injective (W':=E) (Algebra.ofId ℚ K71)

theorem conjPoint_involutive (P:B E) : conjPoint E (conjPoint E P)=P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [conjPoint,Point.map_some,AlgEquiv.coe_algHom,Point.some.injEq]
    exact ⟨conj71_involutive x,conj71_involutive y⟩

theorem conjPoint_emb (P:A E) : conjPoint E (emb71 E P)=emb71 E P := by
  unfold conjPoint emb71
  rw [Point.map_baseChange]

theorem fixed_coordinate (x:K71) (hx:conj71 x=x) :
    algebraMap ℚ K71 x.re=x := by
  have hh := congrArg QuadraticAlgebra.im hx
  change -x.im=x.im at hh
  have hi : x.im=0 := by linarith
  apply QuadraticAlgebra.ext <;> simp [hi]

theorem fixed_point_lift (P:B E) (hP:conjPoint E P=P) :
    ∃ Q:A E, emb71 E Q=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    rw [conjPoint,Point.map_some,Point.some.injEq] at hP
    have hx : algebraMap ℚ K71 x.re=x := fixed_coordinate x hP.1
    have hy : algebraMap ℚ K71 y.re=y := fixed_coordinate y hP.2
    have hn : (E.baseChange ℚ).Nonsingular x.re y.re := by
      apply (E.baseChange_nonsingular (Algebra.ofId ℚ K71).injective x.re y.re).mp
      change (E.baseChange K71).Nonsingular (algebraMap ℚ K71 x.re) (algebraMap ℚ K71 y.re)
      rwa [hx,hy]
    refine ⟨Point.some x.re y.re hn,?_⟩
    change Point.map (W':=E) (Algebra.ofId ℚ K71) (Point.some x.re y.re hn)=_
    rw [Point.map_some,Point.some.injEq]
    exact ⟨hx,hy⟩

theorem trace_fixed (P:B E) : conjPoint E (P+conjPoint E P)=P+conjPoint E P := by
  rw [map_add,conjPoint_involutive,add_comm]

theorem trace_lift (P:B E) : ∃ Q:A E, emb71 E Q=P+conjPoint E P :=
  fixed_point_lift E _ (trace_fixed E P)

theorem rational_three_division_descends (P:A E) (Q:B E)
    (hQ:3 • Q=emb71 E P) : ∃ R:A E, 3 • R=P := by
  obtain ⟨T,hT⟩ := trace_lift E Q
  have htrace : 3 • T=2 • P := by
    apply emb71_injective E
    rw [map_nsmul,map_nsmul,hT,nsmul_add,hQ,← map_nsmul,hQ,conjPoint_emb,two_nsmul]
  refine ⟨P-T,?_⟩
  rw [nsmul_sub,htrace]
  abel

abbrev mod3 (V : Type) [AddCommGroup V] :=
  V ⧸ (nsmulAddMonoidHom (α:=V) 3).range

def quotientEmb : mod3 (A E) →+ mod3 (B E) :=
  QuotientAddGroup.map _ _ (emb71 E) (by
    rintro x ⟨y,rfl⟩
    refine ⟨emb71 E y,?_⟩
    simp [map_nsmul])

theorem quotientEmb_injective : Function.Injective (quotientEmb E) := by
  intro x y he
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective y
  change (quotientEmb E) (QuotientAddGroup.mk P) =
    (quotientEmb E) (QuotientAddGroup.mk Q) at he
  unfold quotientEmb at he
  rw [QuotientAddGroup.map_mk,QuotientAddGroup.map_mk,QuotientAddGroup.eq_iff_sub_mem] at he
  rw [← map_sub] at he
  obtain ⟨R,hR⟩ := he
  have hh : 3 • R=emb71 E (P-Q) := hR
  obtain ⟨T,hT⟩ := rational_three_division_descends E (P-Q) R hh
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨T,hT⟩

#print axioms fixed_point_lift
#print axioms trace_lift
#print axioms rational_three_division_descends
#print axioms quotientEmb_injective
end
end CrossCloseMorning
