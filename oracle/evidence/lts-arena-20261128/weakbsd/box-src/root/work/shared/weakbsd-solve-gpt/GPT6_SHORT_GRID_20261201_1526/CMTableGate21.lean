import CoarseAllNumericAndRealQ
import Coarse21BSD
import SignedSparsePanel
/-!
SOLVE campaign: 21 complete ORIGINAL integer Horner receipts and
21 real exp endpoint receipts are now actually compiled. This theorem
proves EVERY one of the 21 analytic signed Fourier inequalities from
just a SINGLE global exact finite CM coefficient-table identity.
The only extra independent mathematical premise for E2605 BSD is the
published-but-not-formalized rank-one Gross--Zagier--Kolyvagin theorem.

Neither input is hidden. In particular, the polynomial coefficient
identity is not assumed to be verified merely because the external
Python arrays agree numerically: it is an explicit Lean proposition
until a new source certificate proves it.
-/
namespace GPT6ShortGrid
open GPT6Adaptive21 GPT6WitnessBridge GPT6CloseActualEuler
open GPT6SignedBridge GPT6CM GPT6FixedPoint Finset
open FearlessSquarefreeAnalytic GPT6CloseRankThree
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def ExactE2605CMCoefficientTable : Prop :=
  ∀ q : ℝ,
    ((∑ k ∈ eligible 100000,
       GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D k*q^k) =
         GPT6FixedPoint.evaluateTerms
           (GPT6FixedPoint.decodeGaps 1 posHornerWeights) q) ∧
    ((∑ k ∈ eligible 100000,
       GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D k*q^k) =
         GPT6FixedPoint.evaluateTerms
           (GPT6FixedPoint.decodeGaps 9 negHornerWeights) q)

theorem true_signed_coarse_panel_of_only_one_coefficient_table
    (hTable : ExactE2605CMCoefficientTable)
    (k:ℕ) (hk:k<21) :
    (((cell k).p-(cell k).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
       (∑ n ∈ eligible 100000,
          GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (node (k+1)))^n) -
       (∑ n ∈ eligible 100000,
          GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (node k))^n) := by
  obtain ⟨hP,hN,hQL,hQR⟩ :=
    all_21_original_signed_numeric_and_real_q_receipts k hk
  have hNN : 0 ≤ (cell k).p ∧ 0 ≤ (cell k).n := by
    interval_cases k <;> decide
  let p : ℕ := (cell k).p.toNat
  let n : ℕ := (cell k).n.toNat
  have hPC : ((p:ℕ):ℤ) = (cell k).p := Int.toNat_of_nonneg hNN.1
  have hNC : ((n:ℕ):ℤ) = (cell k).n := Int.toNat_of_nonneg hNN.2
  have hZero : ((0:ℕ):ℝ)/CertificateS ≤
     FearlessSeriesBracket.q FearlessExplicit2605.C (node k) := by
    simp only [Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  have hNode : 0 ≤ node (k+1) := by
    have hh := node_mono (Nat.zero_le (k+1))
    rw [node_start] at hh
    linarith
  have hQupper : FearlessSeriesBracket.q FearlessExplicit2605.C
      (node (k+1)) ≤ ((CertificateS:ℕ):ℝ)/CertificateS := by
    have hnon : 0 ≤ FearlessExplicit2605.C * node (k+1) :=
      mul_nonneg FearlessExplicit2605.Cpos.le hNode
    have hexp : FearlessSeriesBracket.q FearlessExplicit2605.C
      (node (k+1)) ≤ 1 := by
      unfold FearlessSeriesBracket.q
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      linarith
    simpa [CertificateS] using hexp
  have hPosMatch := (hTable
    (FearlessSeriesBracket.q FearlessExplicit2605.C (node (k+1)))).1
  have hNegMatch := (hTable
    (FearlessSeriesBracket.q FearlessExplicit2605.C (node k))).2
  have hPcmp : (p:ℝ)/CertificateS ≤
      ((sparseNodeLower CertificateS (coarseRightQLower k) 1
        posHornerWeights:ℕ):ℝ)/CertificateS := by
    rw [hP]
  have hNcmp : ((sparseNodeUpper CertificateS (coarseLeftQUpper k) 9
      negHornerWeights:ℕ):ℝ)/CertificateS ≤ (n:ℝ)/CertificateS := by
    rw [hN]
  have hActual :=
    GPT6SignedBridge.finite_signed_euler_lower_from_sparse_integer_receipts
      GPT6FastE2605.fastE2605Coeff1D (eligible 100000)
      FearlessExplicit2605.C (node k) (node (k+1))
      CertificateS 0 (coarseLeftQUpper k) (coarseRightQLower k)
      CertificateS p n 1 9 posHornerWeights negHornerWeights
      (by decide) hZero hQL hQR hQupper
      hPosMatch hNegMatch hPcmp hNcmp
  rw [GPT6SignedBridge.signed_lowerSum_as_two_nonnegative_polynomials] at hActual
  rw [hPC,hNC] at hActual
  change (((cell k).p - (cell k).n : ℤ):ℝ) / (CertificateS:ℝ) ≤ _
  exact hActual

/-- All 21 original true signed inequalities from ONE exact finite
coefficient polynomial identity. No other unproved numeric hypotheses. -/
theorem all_21_true_signed_panels_of_coefficient_table
    (hTable : ExactE2605CMCoefficientTable) :
    ∀ k<21,
      (((cell k).p-(cell k).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
       (∑ n ∈ eligible 100000,
          GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (node (k+1)))^n) -
       (∑ n ∈ eligible 100000,
          GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (node k))^n) := by
  intro k hk
  exact true_signed_coarse_panel_of_only_one_coefficient_table hTable k hk

theorem E2605_weakBSD_of_exact_CM_table_and_published_GZK
    (hGZK : PublishedGZK2605)
    (hTable : ExactE2605CMCoefficientTable) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
  GPT6Adaptive21.E2605_weakBSD_of_21_adaptive_1D_certificates
    hGZK (all_21_true_signed_panels_of_coefficient_table hTable)

#print axioms true_signed_coarse_panel_of_only_one_coefficient_table
#print axioms all_21_true_signed_panels_of_coefficient_table
#print axioms E2605_weakBSD_of_exact_CM_table_and_published_GZK
end GPT6ShortGrid
