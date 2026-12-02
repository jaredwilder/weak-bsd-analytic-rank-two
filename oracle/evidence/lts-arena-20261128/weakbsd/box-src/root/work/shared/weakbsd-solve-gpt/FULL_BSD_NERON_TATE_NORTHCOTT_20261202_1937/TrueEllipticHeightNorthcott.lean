import ActualNeronTateQuadraticScaling
import Mathlib.NumberTheory.Height.NumberField
/-! TRUE NORTHCOTT property for naive Weil height on the ACTUAL
elliptic group of y²=x³-bx over every number field. This must account
for both affine ±Y coordinates and infinity; proves finite fibers
of actual elliptic point -> Option x and combines Northcott of x-height.
Not a finite-dimensional proxy elliptic group. -/
namespace FullBSDNorthcott
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDNT
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
 [NumberField K]

noncomputable def shortOptionX (b:K): (curve b).toAffine.Point → Option K
 | Point.zero=>none
 | Point.some x _ _=>some x

noncomputable def shortOptionLogHeight (o:Option K):ℝ :=
  o.elim 0 (Height.logHeight₁ : K→ℝ)

theorem true_height_eq_option_x_height (b:K)
  (P:(curve b).toAffine.Point) :
  shortNaiveHeight b P=shortOptionLogHeight (shortOptionX b P) := by
  cases P with
  | zero=>
      change Height.logHeight ![(1:K),0]=0
      exact true_short_height_zero b
  | some x y h =>
      change Height.logHeight ![x,(1:K)] = Height.logHeight₁ x
      exact (Height.logHeight₁_eq_logHeight x).symm

theorem true_option_x_fibers_finite (b:K)(o:Option K) :
  {P:(curve b).toAffine.Point | shortOptionX b P=o}.Finite := by
  cases o with
  | none =>
      apply (Set.finite_singleton (0:(curve b).toAffine.Point)).subset
      intro P hp
      cases P with
      | zero => rfl
      | some x y h => simp [shortOptionX] at hp
  | some x =>
      by_cases hEx : ∃P:(curve b).toAffine.Point, shortOptionX b P=some x
      · obtain ⟨Q,hQ⟩ := hEx
        have hs : ({Q,-Q}:Set (curve b).toAffine.Point).Finite := by simp
        apply hs.subset
        intro P hP
        cases P with
        | zero => simp [shortOptionX] at hP
        | some a ya ha =>
            cases Q with
            | zero => simp [shortOptionX] at hQ
            | some z yz hz =>
                have hpx : a=x := Option.some.inj (by simpa [shortOptionX] using hP)
                have hqx : z=x := Option.some.inj (by simpa [shortOptionX] using hQ)
                have hcoord : a=z := hpx.trans hqx.symm
                have hor := (Point.X_eq_iff (h₁:=ha) (h₂:=hz)).mp hcoord
                simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hor
      · apply Set.finite_empty.subset
        intro P hP
        exact (hEx ⟨P,hP⟩).elim

theorem true_short_height_Northcott
  (b:K) (B:ℝ) :
  {P:(curve b).toAffine.Point | shortNaiveHeight b P≤B}.Finite := by
  let s:Set (curve b).toAffine.Point := {P|shortNaiveHeight b P≤B}
  have ho : {o:Option K | shortOptionLogHeight o≤B}.Finite := by
    have hf : {x:K | Height.logHeight₁ x≤B}.Finite :=
      NumberField.finite_setOfPred_logHeight₁_le K B
    apply ((Set.finite_singleton none).union (hf.image Option.some)).subset
    intro o h
    cases o with
    | none => exact Or.inl (by simp)
    | some x =>
       exact Or.inr ⟨x,by simpa [shortOptionLogHeight] using h,rfl⟩
  have himage : (shortOptionX b '' s).Finite := ho.subset (by
    intro o ho
    obtain ⟨P,hP,hpo⟩ := ho
    change shortNaiveHeight b P≤B at hP
    rw [true_height_eq_option_x_height] at hP
    simpa [hpo] using hP)
  apply Set.Finite.of_finite_fibers (shortOptionX b) himage
  intro o _
  exact (true_option_x_fibers_finite b o).inter_of_right s

#print axioms true_height_eq_option_x_height
#print axioms true_option_x_fibers_finite
#print axioms true_short_height_Northcott
end
end FullBSDNorthcott
