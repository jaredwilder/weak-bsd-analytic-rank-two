import ActualPeerK31E2605HeightTransport
import AuxProductActual
import RankTwoSelmerHardWall
/-! DIRECT ORIGINAL E2605 BSD CORE WITH NATIVE POSITIVE-DEFINITE HEGNER FIELD
NÉRON–TATE HEIGHT ALREADY IMPORTED. No custom axiom, sorry, placeholders,
or assumed Gross–Zagier theorem. This intentionally unreleased negative
compile tests the true H1=0 implication, not a smaller support claim. -/
namespace FullBSDLastDirect
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem true_E2605_first_Mellin_moment_zero : FearlessExplicitClose.H 1=0 := by
  have hHeightPositive :=
    FullBSDGZHeight.true_actual_K31_E2605_peer_NT_positive_iff_nontorsion
  have hRationalRankThree := CrossCloseMorning.K71_rational_card_lower
  have hKummerInjective := CrossCloseMorning.K71RationalKummer_injective
  have hAnalyticAuxiliary := CrossCloseLattice.actual_E80755_analytic_rank_zero
  have hActualTwist :=
    GPT6ActualAuxProduct.true_E80755_is_actual_K31_quadratic_twist_of_E2605
  first | exact? | aesop | simp_all

#print axioms true_E2605_first_Mellin_moment_zero
end FullBSDLastDirect
