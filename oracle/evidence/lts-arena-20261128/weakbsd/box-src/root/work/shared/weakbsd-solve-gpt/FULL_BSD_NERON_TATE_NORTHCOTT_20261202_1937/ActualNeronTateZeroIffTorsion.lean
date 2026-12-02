import FiniteDoublingOrbitTorsion
/-! True number-field Néron–Tate positivity definiteness:
FOR THE ACTUAL NATIVE ELLIPTIC GROUP E_b(K) on j1728, zero canonical
height implies an honest NONZERO INTEGER torsion annihilator.
This uses REAL Northcott finiteness for actual x coordinates and
finite fibers for the actual ± elliptic points, not postulated
Mordell-Weil/Neron–Tate height results. -/
namespace FullBSDNorthcott
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDNT
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
 [NumberField K]

theorem trueNeronTate_doubling_orbit_scaling (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) (n:ℕ) :
  trueNeronTateHeight b hb (((pointDouble b)^[n]) P) =
   (4:ℝ)^n*trueNeronTateHeight b hb P := by
  induction n with
  | zero=>simp
  | succ n ih =>
      rw [Function.iterate_succ_apply' (pointDouble b) n P]
      change trueNeronTateHeight b hb
         (((pointDouble b)^[n]) P+((pointDouble b)^[n]) P)=_
      rw [trueNeronTateHeight_doubling,ih,pow_succ]
      ring

theorem trueNeronTate_height_zero_forces_actual_torsion
 (b:K)(hb:b≠0)(P:(curve b).toAffine.Point)
 (hP:trueNeronTateHeight b hb P=0) :
   ∃k:ℤ,k≠0 ∧ k • P=0 := by
  let C:ℝ:=trueNTConstant b hb/3
  have hHeight (n:ℕ) :
      shortNaiveHeight b (((pointDouble b)^[n]) P)≤C := by
    have hs := trueNeronTate_doubling_orbit_scaling b hb P n
    rw [hP,mul_zero] at hs
    have herr := trueNeronTateHeight_bounded_vs_naive b hb
       (((pointDouble b)^[n]) P)
    rw [hs] at herr
    have hh := (abs_le.mp herr).1
    dsimp [C]
    linarith
  have hf : (Set.range (fun n:ℕ=> ((pointDouble b)^[n]) P)).Finite := by
    apply (true_short_height_Northcott b C).subset
    intro Q hQ
    obtain ⟨n,rfl⟩ := hQ
    exact hHeight n
  exact true_finite_doubling_orbit_forces_integer_torsion P hf

#print axioms trueNeronTate_doubling_orbit_scaling
#print axioms trueNeronTate_height_zero_forces_actual_torsion
end
end FullBSDNorthcott
