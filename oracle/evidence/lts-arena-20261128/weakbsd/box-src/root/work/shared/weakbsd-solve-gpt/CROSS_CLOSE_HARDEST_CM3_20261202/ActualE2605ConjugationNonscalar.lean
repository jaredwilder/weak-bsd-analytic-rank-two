import ActualE2605ConjugationCurve
/-! Unconditionally disprove scalar -I complex conjugation on the
actual E2605[3] three-torsion over Qbar. Uses actual square-root
branches and arithmetic complex embedding, not a surrogate GL₂(F₃)
or an assumed determinant/Weil pairing. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseThree
open CrossCloseKummerFp CrossCloseSah CrossCloseOdd CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_torsion_branch_x_fixed_of_all_negative
    (x y:L71) (h:(CrossCloseThree.E (2605:L71)).Nonsingular x y)
    (h3:3 • (Point.some x y h : (CrossCloseThree.E (2605:L71)).Point)=0)
    (hneg:∀ t:VQ71,complexConj71 • t = -t) :
    complexConj71 x=x := by
  let P:AQ71 := actual2605PointEquiv (Point.some x y h)
  have hP : P = Point.some x y (E2605_geo_three_curve_eq ▸ h) :=
    actual2605PointEquiv_some x y h
  have h3P : 3 • P = 0 := by
    rw [←map_nsmul]
    exact (congrArg actual2605PointEquiv h3).trans (map_zero actual2605PointEquiv)
  let t:VQ71 := ⟨P,h3P⟩
  have hh := congrArg Subtype.val (hneg t)
  change complexConj71 • P = -P at hh
  rw [hP] at hh
  simp only [galois_smul_eq,Point.map_some,Point.neg_some,Point.some.injEq] at hh
  exact hh.1

theorem actual_E2605_complex_conjugation_not_scalar_minus_one :
    ∃ t:VQ71,complexConj71 • t ≠ -t := by
  by_contra hh
  push Not at hh
  have hneg : ∀ t:VQ71, complexConj71 • t=-t := hh
  obtain ⟨P,Q,xp,xm,hP0,hQ0,hP,hQ,h3P,h3Q,hprod⟩ :=
    two_branch_threetorsion_points (2605:L71) (by norm_num)
  obtain ⟨yp,hyp,hPeq⟩:=hP
  obtain ⟨ym,hym,hQeq⟩:=hQ
  subst P
  subst Q
  have hcxp : complexConj71 xp=xp :=
    actual_torsion_branch_x_fixed_of_all_negative xp yp hyp h3P hneg
  have hcxm : complexConj71 xm=xm :=
    actual_torsion_branch_x_fixed_of_all_negative xm ym hym h3Q hneg
  have hxp : star (embedding71 xp)=embedding71 xp := by
    rw [←conj_embedding,hcxp]
  have hxm : star (embedding71 xm)=embedding71 xm := by
    rw [←conj_embedding,hcxm]
  have hprod' : (3:ℂ)*((embedding71 xp)^2*(embedding71 xm)^2) =
      -((2605:ℂ)^4) := by
    have he := congrArg embedding71 hprod
    simpa only [map_mul,map_pow,map_neg,map_ofNat,map_natCast] using he
  exact complex_two_real_squares_impossible
    (embedding71 xp) (embedding71 xm) (2605:ℂ) hxp hxm
    (by norm_num) (by norm_num) hprod'

#print axioms actual_torsion_branch_x_fixed_of_all_negative
#print axioms actual_E2605_complex_conjugation_not_scalar_minus_one
end
end CrossCloseCM3
