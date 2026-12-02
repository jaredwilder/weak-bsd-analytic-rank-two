import ActualNeronTateZeroIffTorsion
/-! True arithmetic Néron–Tate positivity definiteness modulo torsion:
for any nonsingular elliptic curve y²=x³-bx over every number field,
canonical height ZERO IFF actual elliptic group point has nonzero
INTEGER torsion annihilator. This is the Northcott/height argument
needed for Heegner height nonzero iff infinite order. No postulated
positivity/Neron height/Mordell-Weil finiteness. -/
namespace FullBSDNorthcott
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDNT
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
 [NumberField K]

theorem trueNeronTate_zero_iff_integer_torsion
 (b:K)(hb:b≠0)(P:(curve b).toAffine.Point) :
  trueNeronTateHeight b hb P=0 ↔ ∃k:ℤ,k≠0 ∧ k • P=0 := by
  constructor
  · exact trueNeronTate_height_zero_forces_actual_torsion b hb P
  · rintro ⟨k,hk,hzero⟩
    cases k with
    | ofNat n =>
        have hn:n≠0 := by
          intro hz
          subst n
          exact hk rfl
        have hs:n • P=0 := by
          change ((n:ℤ) • P)=0 at hzero
          rwa [natCast_zsmul] at hzero
        exact trueNeronTateHeight_torsion_zero b hb n hn P hs
    | negSucc n =>
        have hs:(n+1) • P=0 := by
          have hneg : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
          rw [hneg,neg_zsmul] at hzero
          have hh : (((n+1:ℕ):ℤ) • P)=0 := neg_eq_zero.mp hzero
          rwa [natCast_zsmul] at hh
        exact trueNeronTateHeight_torsion_zero b hb (n+1) (by omega) P hs

theorem trueNeronTate_positive_iff_nontorsion
 (b:K)(hb:b≠0)(P:(curve b).toAffine.Point) :
  0 < trueNeronTateHeight b hb P ↔
    ¬∃k:ℤ,k≠0 ∧ k • P=0 := by
  have hn := trueNeronTateHeight_nonnegative b hb P
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_,hneq⟩
    intro ht
    exact hneq ((trueNeronTate_zero_iff_integer_torsion b hb P).mpr ht).symm
  · intro ht
    refine ⟨hn,?_⟩
    intro hz
    exact ht ((trueNeronTate_zero_iff_integer_torsion b hb P).mp hz.symm)

#print axioms trueNeronTate_zero_iff_integer_torsion
#print axioms trueNeronTate_positive_iff_nontorsion
end
end FullBSDNorthcott
