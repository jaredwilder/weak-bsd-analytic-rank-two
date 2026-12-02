import ActualOddPrimeDescent
import ThreeTorsion
/-! Genuine mod-3 arithmetic: a Galois-stable order-three line forces
sqrt(3) into the BASE field, even when its generating point is not rational.
No Galois representation surjectivity or Frobenius selection is assumed. -/
namespace GPT62Null
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
set_option maxHeartbeats 10000000
theorem three_x_equation {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (a : K) (E : Affine K) (hE : E=(short a).toAffine)
    (x y : K) (h : E.Nonsingular x y)
    (hp : 3 • (Point.some x y h : E.Point)=0) :
    3*(x^2-a^2)^2=4*a^4 := by
  let P : E.Point := Point.some x y h
  have hn : P≠0 := by simp [P]
  have h2 : P+P = -P := by
    change 3 • P=0 at hp
    rw [three_nsmul] at hp
    exact eq_neg_of_add_eq_zero_right hp
  have hy : y≠ E.negY x y := by
    intro he
    have hh : P+P=0 := Point.add_self_of_Y_eq he
    rw [hh] at h2
    exact hn (by simpa using h2.symm)
  have hy0 : y≠0 := by
    intro he
    apply hy
    simp [hE,short,negY,he]
  change Point.some x y h + Point.some x y h = -Point.some x y h at h2
  rw [Point.add_some (fun hh => hy hh.2),Point.neg_some] at h2
  have hx := (Point.some.inj h2).1
  rw [addX,slope_of_Y_ne rfl hy] at hx
  simp [hE,short,negY] at hx
  have he : y^2=x^3-a^2*x := by
    have hh := (E.equation_iff x y).mp h.1
    simpa [hE,short,sub_eq_add_neg] using hh
  have hs : ((3*x^2-a^2)/(2*y))^2 = 3*x := by
    rw [show 2*y=y+y by ring,sub_eq_add_neg]
    linear_combination hx
  field_simp [hy0] at hs
  linear_combination -hs-12*x*he

theorem sign_stable_three_forces_square {k K : Type*}
    [Field k] [CharZero k] [DecidableEq k] [Field K] [CharZero K] [DecidableEq K]
    [Algebra k K] [IsGalois k K] (a : k) (ha:a≠0)
    (E : Affine k) (hE : E=(short a).toAffine)
    (P : (E.baseChange K).Point) (hp:3 • P=0) (hn:P≠0)
    (hline : ∀ g : K ≃ₐ[k] K, Point.map (W':=E) g.toAlgHom P=P ∨ Point.map (W':=E) g.toAlgHom P= -P) :
    IsSquare (3:k) := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hEC : E.baseChange K = (short (algebraMap k K a)).toAffine := by
      rw [hE]
      ext <;> simp [short,Affine.baseChange,WeierstrassCurve.baseChange]
    have hfixed (g : K ≃ₐ[k] K) : g x=x := by
      rcases hline g with h1|h1
      · rw [Point.map_some] at h1
        exact (Point.some.inj h1).1
      · rw [Point.map_some,Point.neg_some] at h1
        exact (Point.some.inj h1).1
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr hfixed
    have hh := three_x_equation (algebraMap k K a) (E.baseChange K) hEC x y h hp
    have hb' : 3*(b^2-a^2)^2=4*a^4 := by
      apply (algebraMap k K).injective
      simpa only [map_mul,map_pow,map_sub,map_ofNat,hb] using hh
    refine ⟨3*(b^2-a^2)/(2*a^2),?_⟩
    field_simp [ha]
    linear_combination -hb'

theorem rational_three_not_square : ¬IsSquare (3:ℚ) := by
  exact fun h => (show Nat.Prime 3 by decide).not_isSquare ((Rat.isSquare_natCast_iff (n:=3)).mp h)

open CrossCloseE2605 CrossCloseKummerFp
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_three_orbit_escapes_sign (P:Geo) (hp:3 • P=0) (hn:P≠0) :
    ∃ g:G,g • P≠P ∧ g • P≠ -P := by
  by_contra! h
  have he : E=(short (2605:ℚ)).toAffine := by
    ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,short]
  exact rational_three_not_square
    (sign_stable_three_forces_square (2605:ℚ) (by norm_num) E he P hp hn (fun g => by
      change g • P=P ∨ g • P= -P
      by_cases hg : g • P=P
      · exact Or.inl hg
      · exact Or.inr (h g hg)))

theorem actual_three_orbit_escapes_span (P : torsion Geo 3) (hn:P≠0) :
    ∃ g:G, g • P ∉ Submodule.span (ZMod 3) ({P} : Set (torsion Geo 3)) := by
  have hn' : P.val≠0 := fun h => hn (Subtype.ext h)
  obtain ⟨g,hg1,hg2⟩ := actual_three_orbit_escapes_sign P.val P.property hn'
  refine ⟨g,?_⟩
  intro h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  fin_cases r
  · change (0:ZMod 3) • P=g • P at hr
    rw [zero_smul] at hr
    exact hn (by simpa [smul_smul] using congrArg (fun x : torsion Geo 3 => g⁻¹ • x) hr.symm)
  · change (1:ZMod 3) • P=g • P at hr
    rw [one_smul] at hr
    exact hg1 (congrArg Subtype.val hr.symm)
  · have hr' : (2:ZMod 3) • P= -P := by
      rw [show (2:ZMod 3) = -1 by decide,neg_one_smul]
    exact hg2 (congrArg Subtype.val (hr.symm.trans hr'))
end
#print axioms three_x_equation
#print axioms sign_stable_three_forces_square
#print axioms actual_three_orbit_escapes_sign
#print axioms actual_three_orbit_escapes_span
end GPT62Null
