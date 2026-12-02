import ActualK31HeegnerHeight
import K31TwistModel
/-! TRUE zero-assumption identification of the new GZ-normalized
canonical positive-definite height with the exact native
E2605/Q(sqrt(-31)) Weierstrass model used by peers in the
actual E80755 quadratic twist and native Hasse-Weil L-product.
Closes a concrete cross-session curve-model mismatch; the true
Gross–Zagier/L'(1) height identity is NOT yet established. -/
namespace FullBSDGZHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠(-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq GPT6ActualAuxProduct.K31 := Classical.decEq _
local instance : NumberField GPT6ActualAuxProduct.K31 := NumberField.of_module_finite ℚ _

theorem true_actual_K31_E2605_peer_model_eq :
  (curve (6786025:GPT6ActualAuxProduct.K31)).toAffine =
  ((FearlessSquarefreeAnalytic.W 2605).baseChange GPT6ActualAuxProduct.K31).toAffine := by
  ext <;> norm_num [CrossCloseOdd.curve,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.baseChange]

private def pointTransport {A B:Affine GPT6ActualAuxProduct.K31} (h:A=B) :
  A.Point ≃+ B.Point := h ▸ AddEquiv.refl A.Point

def truePeerK31E2605PointToHeightModel :
  (((FearlessSquarefreeAnalytic.W 2605).baseChange GPT6ActualAuxProduct.K31).toAffine.Point) ≃+
    E2605K31 :=
  pointTransport true_actual_K31_E2605_peer_model_eq.symm

noncomputable def true_peer_actual_K31_E2605_standardNeronTateHeight
  (P:((FearlessSquarefreeAnalytic.W 2605).baseChange GPT6ActualAuxProduct.K31).toAffine.Point) : ℝ :=
  actualK31HeegnerNeronTateHeight (truePeerK31E2605PointToHeightModel P)

theorem true_actual_K31_E2605_peer_NT_positive_iff_nontorsion
  (P:((FearlessSquarefreeAnalytic.W 2605).baseChange GPT6ActualAuxProduct.K31).toAffine.Point) :
  0<true_peer_actual_K31_E2605_standardNeronTateHeight P ↔
    ¬∃k:ℤ,k≠0 ∧ k • P=0 := by
  rw [true_peer_actual_K31_E2605_standardNeronTateHeight,
      actual_K31_E2605_NeronTate_height_positive_iff_infinite_order]
  constructor
  · intro hn ⟨k,hk,hz⟩
    apply hn
    refine ⟨k,hk,?_⟩
    calc
      k • truePeerK31E2605PointToHeightModel P =
        truePeerK31E2605PointToHeightModel (k • P) := (map_zsmul _ _ _).symm
      _ = truePeerK31E2605PointToHeightModel 0 := by rw [hz]
      _ = 0 := map_zero _
  · intro hn ⟨k,hk,hz⟩
    apply hn
    refine ⟨k,hk,?_⟩
    apply truePeerK31E2605PointToHeightModel.injective
    calc
      truePeerK31E2605PointToHeightModel (k • P) =
        k • truePeerK31E2605PointToHeightModel P := map_zsmul _ _ _
      _ = 0 := hz
      _ = truePeerK31E2605PointToHeightModel 0 := (map_zero _).symm

#print axioms true_actual_K31_E2605_peer_model_eq
#print axioms truePeerK31E2605PointToHeightModel
#print axioms true_actual_K31_E2605_peer_NT_positive_iff_nontorsion
end
end FullBSDGZHeight
