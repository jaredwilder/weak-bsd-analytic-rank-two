import Horner25KAll
import Adaptive25kConditionalClose
import SignedSparsePanel
import E2605OneDimSupported
/-!
SHARPEST FINITARY E2605 RANK-THREE BSD PATH (K=25000).
All 21 signed rational Horner panel receipts (42 checks), all 22
true q endpoints, all 21 variable-error arithmetic witnesses, real
log-cube inequalities, true first25000 elliptic coefficient-series tail
in both temporal regimes, and nonnegative remote moment are PROVED.

The ONE open *arithmetic* premise is equality of 2 explicit real
polynomials for ALL real q between the original true E2605 coefficients
and the untrusted 2411-term sparse data list. This equality is a
finite coefficient table identity, not an analytic rank hypothesis.
The OTHER open premise is the published GZK rank-one implication.
Neither premise is being claimed unconditional. No universal BSD.
-/
namespace GPT6Fast25K
open GPT6Adaptive21 GPT6FixedPoint GPT6CloseActualEuler GPT6CloseGrid
open GPT6SignedBridge GPT6CM GPT6CloseRankThree FearlessSquarefreeAnalytic
open FearlessGridWitness Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

noncomputable def eligible25k : Finset ℕ :=
  (GPT6CloseActualEuler.selected 25000).filter
    (fun n => GPT6CM.allowableExponent n)

/-- The only NUMERICAL algebraic premise needed after every actual
transcendental inequality and truncated integer Horner receipt is
kernel proved: equality of two finite real polynomials coefficient-by-
coefficient, now with just 2411 nonzero supplied candidate weights. -/
def Exact25kCMCoefficientTable : Prop :=
  ∀ q : ℝ,
    ((∑ k ∈ eligible25k,
       GPT6SignedBridge.posPart GPT6CloseActualEuler.a k*q^k) =
       GPT6FixedPoint.evaluateTerms
         (GPT6FixedPoint.decodeGaps 1 posHornerWeights25K) q) ∧
    ((∑ k ∈ eligible25k,
       GPT6SignedBridge.negPart GPT6CloseActualEuler.a k*q^k) =
       GPT6FixedPoint.evaluateTerms
         (GPT6FixedPoint.decodeGaps 9 negHornerWeights25K) q)

private theorem hS25K : 0 < CertificateS25K := by decide
private theorem hScale25K : (CertificateS25K:ℝ) =
    (FearlessGridWitness.S:ℝ) := by norm_num [CertificateS25K,FearlessGridWitness.S]

/-- All 21 of the ORIGINAL actual Hasse--Weil signed finite Fourier
panel lower inequalities are discharged from the ONE exact coefficient
polynomial equality. This applies the generic sparse-Horner interval
soundness theorem to 42 separately kernel-certified integer inequalities
at the 22 genuine q endpoints. -/
theorem actual_signed_panel_of_exact_25k_table
    (hTable : Exact25kCMCoefficientTable)
    (i : ℕ) (hi : i < 21) :
    (((newCell i).p-(newCell i).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ GPT6CloseActualEuler.selected 25000,
         GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
           FearlessExplicit2605.C (node i) (node (i+1)) n) := by
  have hq0 := GPT6Adaptive21.all_node_q i (by omega)
  have hq1 := GPT6Adaptive21.all_node_q (i+1) (by omega)
  obtain ⟨hpos,hneg⟩ := hTable
      (FearlessSeriesBracket.q FearlessExplicit2605.C (node (i+1)))
  have hneg0 := (hTable (FearlessSeriesBracket.q FearlessExplicit2605.C (node i))).2
  have hhorner := all_horner25 i hi
  have hPN := new_p_n_nonneg i hi
  have hSigned :
      (((((newCell i).p.toNat:ℤ)-((newCell i).n.toNat:ℤ)):ℤ):ℝ)/
          (CertificateS25K:ℝ) ≤
      (∑ n ∈ eligible25k,
        GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
          FearlessExplicit2605.C (node i) (node (i+1)) n) := by
    have hS : 0 < CertificateS25K := hS25K
    have hlow : ((newCell i).p.toNat:ℝ)/CertificateS25K ≤
        ((sparseNodeLower CertificateS25K (qLo (i+1)) 1
          posHornerWeights25K:ℕ):ℝ)/CertificateS25K := by
      rw [hhorner.1]
    have hhigh : ((sparseNodeUpper CertificateS25K (qHi i) 9
          negHornerWeights25K:ℕ):ℝ)/CertificateS25K ≤
        ((newCell i).n.toNat:ℝ)/CertificateS25K := by
      rw [hhorner.2]
    exact finite_signed_euler_lower_from_sparse_integer_receipts
      GPT6CloseActualEuler.a eligible25k FearlessExplicit2605.C
      (node i) (node (i+1))
      CertificateS25K (qLo i) (qHi i) (qLo (i+1)) (qHi (i+1))
      ((newCell i).p.toNat) ((newCell i).n.toNat)
      1 9 posHornerWeights25K negHornerWeights25K
      hS hq0.1 hq0.2 hq1.1 hq1.2 hpos hneg0 hlow hhigh
  have hP : (((newCell i).p.toNat:ℤ)) = (newCell i).p :=
    Int.toNat_of_nonneg hPN.1
  have hN : (((newCell i).n.toNat:ℤ)) = (newCell i).n :=
    Int.toNat_of_nonneg hPN.2
  rw [hP,hN,hScale25K] at hSigned
  have hsum :
      (∑ n ∈ GPT6CloseActualEuler.selected 25000,
         GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
           FearlessExplicit2605.C (node i) (node (i+1)) n) =
      (∑ n ∈ eligible25k,
        GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
           FearlessExplicit2605.C (node i) (node (i+1)) n) := by
    exact GPT6CM.E2605_selected_lowerTerm_reduce_to_allowable
      25000 FearlessExplicit2605.C (node i) (node (i+1))
  rw [hsum]
  exact hSigned

/-- All 21 panels are now discharged from one pure finite polynomial
equality. Only this quantitative CM coefficient-table identity and the
published (unformalized) GZK theorem prevent an unconditional E2605 BSD. -/
theorem E2605_weakBSD_of_exact_25k_table_and_GZK
    (hGZK : PublishedGZK2605)
    (hTable : Exact25kCMCoefficientTable) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_weakBSD_of_21_signed_25k_panels hGZK
    (fun i hi => actual_signed_panel_of_exact_25k_table hTable i hi)

#print axioms actual_signed_panel_of_exact_25k_table
#print axioms E2605_weakBSD_of_exact_25k_table_and_GZK
end GPT6Fast25K
