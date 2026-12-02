import CoarseQBridge
import CoarseHorner_00
import CoarseHorner_01
import CoarseHorner_02
import CoarseHorner_03
import CoarseHorner_04
import CoarseHorner_05
import CoarseHorner_06
import CoarseHorner_07
import CoarseHorner_08
import CoarseHorner_09
import CoarseHorner_10
import CoarseHorner_11
import CoarseHorner_12
import CoarseHorner_13
import CoarseHorner_14
import CoarseHorner_15
import CoarseHorner_16
import CoarseHorner_17
import CoarseHorner_18
import CoarseHorner_19
import CoarseHorner_20
/-! A true kernel audit of all 42 exact original coarse-grid Horner
calculations. Only the original untrusted sparse weight table remains to
be proved equal to the true CM coefficient function; there is no numeric
axiom or Python evaluator in these theorems. -/
namespace GPT6Adaptive21
open GPT6WitnessBridge GPT6FixedPoint GPT6ShortGrid
open FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem horner_00 :
    sparseNodeLower CertificateS (qLo 1) 1 posHornerWeights =
       (cell 0).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 0) 9 negHornerWeights =
       (cell 0).n.toNat := by
  have hl : qLo 1 = 99880670748856874521497234295391326 := by decide
  have hu : qHi 0 = 99957371058716215658864876725519763 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_00_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_00_negative_integer_exact⟩

theorem horner_01 :
    sparseNodeLower CertificateS (qLo 2) 1 posHornerWeights =
       (cell 1).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 1) 9 negHornerWeights =
       (cell 1).n.toNat := by
  have hl : qLo 2 = 99756732796057614450753277909527284 := by decide
  have hu : qHi 1 = 99880670776826740273362813121982866 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_01_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_01_negative_integer_exact⟩

theorem horner_02 :
    sparseNodeLower CertificateS (qLo 3) 1 posHornerWeights =
       (cell 2).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 2) 9 negHornerWeights =
       (cell 2).n.toNat := by
  have hl : qLo 3 = 99559790065947479260020634006497759 := by decide
  have hu : qHi 2 = 99756732853042191865361547563358227 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_02_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_02_negative_integer_exact⟩

theorem horner_03 :
    sparseNodeLower CertificateS (qLo 4) 1 posHornerWeights =
       (cell 3).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 3) 9 negHornerWeights =
       (cell 3).n.toNat := by
  have hl : qLo 4 = 99264437136388920294054016774865478 := by decide
  have hu : qHi 3 = 99559790168963374325891065892693716 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_03_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_03_negative_integer_exact⟩

theorem horner_04 :
    sparseNodeLower CertificateS (qLo 5) 1 posHornerWeights =
       (cell 4).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 4) 9 negHornerWeights =
       (cell 4).n.toNat := by
  have hl : qLo 5 = 98842555032196903895992220890824817 := by decide
  have hu : qHi 4 = 99264437308266178990596418435982376 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_04_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_04_negative_integer_exact⟩

theorem horner_05 :
    sparseNodeLower CertificateS (qLo 6) 1 posHornerWeights =
       (cell 5).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 5) 9 negHornerWeights =
       (cell 5).n.toNat := by
  have hl : qLo 6 = 98216277492425795368248885623793234 := by decide
  have hu : qHi 5 = 98842555302078113512833001949679057 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_05_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_05_negative_integer_exact⟩

theorem horner_06 :
    sparseNodeLower CertificateS (qLo 7) 1 posHornerWeights =
       (cell 6).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 6) 9 negHornerWeights =
       (cell 6).n.toNat := by
  have hl : qLo 7 = 97361004815951008633786651294688737 := by decide
  have hu : qHi 6 = 98216277907013037615846055109609457 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_06_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_06_negative_integer_exact⟩

theorem horner_07 :
    sparseNodeLower CertificateS (qLo 8) 1 posHornerWeights =
       (cell 7).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 7) 9 negHornerWeights =
       (cell 7).n.toNat := by
  have hl : qLo 8 = 96178767464254116049842348863151011 := by decide
  have hu : qHi 7 = 97361005426641203352778082814524454 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_07_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_07_negative_integer_exact⟩

theorem horner_08 :
    sparseNodeLower CertificateS (qLo 9) 1 posHornerWeights =
       (cell 8).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 8) 9 negHornerWeights =
       (cell 8).n.toNat := by
  have hl : qLo 9 = 94587324521808643039692080038479752 := by decide
  have hu : qHi 8 = 96178768343111429277794433186590575 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_08_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_08_negative_integer_exact⟩

theorem horner_09 :
    sparseNodeLower CertificateS (qLo 10) 1 posHornerWeights =
       (cell 9).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 9) 9 negHornerWeights =
       (cell 9).n.toNat := by
  have hl : qLo 10 = 92359907450624474372605706524539409 := by decide
  have hu : qHi 9 = 94587325756263456760781100295592083 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_09_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_09_negative_integer_exact⟩

theorem horner_10 :
    sparseNodeLower CertificateS (qLo 11) 1 posHornerWeights =
       (cell 10).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 10) 9 negHornerWeights =
       (cell 10).n.toNat := by
  have hl : qLo 11 = 89468169474381151412141425480640538 := by decide
  have hu : qHi 10 = 92359909172210934016558664614152911 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_10_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_10_negative_integer_exact⟩

theorem horner_11 :
    sparseNodeLower CertificateS (qLo 12) 1 posHornerWeights =
       (cell 11).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 11) 9 negHornerWeights =
       (cell 11).n.toNat := by
  have hl : qLo 12 = 85304273844392202196800398319009186 := by decide
  have hu : qHi 11 = 89468171809542117550496239308927868 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_11_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_11_negative_integer_exact⟩

theorem horner_12 :
    sparseNodeLower CertificateS (qLo 13) 1 posHornerWeights =
       (cell 12).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 12) 9 negHornerWeights =
       (cell 12).n.toNat := by
  have hl : qLo 13 = 79691002530812104864828334711257180 := by decide
  have hu : qHi 12 = 85304277024355849778641345157434471 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_12_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_12_negative_integer_exact⟩

theorem horner_13 :
    sparseNodeLower CertificateS (qLo 14) 1 posHornerWeights =
       (cell 13).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 13) 9 negHornerWeights =
       (cell 13).n.toNat := by
  have hl : qLo 14 = 71367320563122233783814488099421063 := by decide
  have hu : qHi 13 = 79691006773721428800691644694603092 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_13_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_13_negative_integer_exact⟩

theorem horner_14 :
    sparseNodeLower CertificateS (qLo 15) 1 posHornerWeights =
       (cell 14).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 14) 9 negHornerWeights =
       (cell 14).n.toNat := by
  have hl : qLo 15 = 60577005727294384970217204781314870 := by decide
  have hu : qHi 14 = 71367326209335690151768076877968497 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_14_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_14_negative_integer_exact⟩

theorem horner_15 :
    sparseNodeLower CertificateS (qLo 16) 1 posHornerWeights =
       (cell 15).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 15) 9 negHornerWeights =
       (cell 15).n.toNat := by
  have hl : qLo 16 = 47481108150406943686307729371379368 := by decide
  have hu : qHi 15 = 60577012848756155237910277273387684 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_15_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_15_negative_integer_exact⟩

theorem horner_16 :
    sparseNodeLower CertificateS (qLo 17) 1 posHornerWeights =
       (cell 16).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 16) 9 negHornerWeights =
       (cell 16).n.toNat := by
  have hl : qLo 17 = 34513747106040192960895344150322809 := by decide
  have hu : qHi 16 = 47481116444819605185810239149131892 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_16_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_16_negative_integer_exact⟩

theorem horner_17 :
    sparseNodeLower CertificateS (qLo 18) 1 posHornerWeights =
       (cell 17).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 17) 9 negHornerWeights =
       (cell 17).n.toNat := by
  have hl : qLo 18 = 23214651932190412706687245504534216 := by decide
  have hu : qHi 17 = 34513755717167555434146515479724836 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_17_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_17_negative_integer_exact⟩

theorem horner_18 :
    sparseNodeLower CertificateS (qLo 19) 1 posHornerWeights =
       (cell 18).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 18) 9 negHornerWeights =
       (cell 18).n.toNat := by
  have hl : qLo 19 = 14008750303560857245824882483148221 := by decide
  have hu : qHi 18 = 23214659883393477628769840037569650 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_18_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_18_negative_integer_exact⟩

theorem horner_19 :
    sparseNodeLower CertificateS (qLo 20) 1 posHornerWeights =
       (cell 19).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 19) 9 negHornerWeights =
       (cell 19).n.toNat := by
  have hl : qLo 20 = 7476393112184237569832024302228263 := by decide
  have hu : qHi 19 = 14008756761183529906511575601942335 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_19_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_19_negative_integer_exact⟩

theorem horner_20 :
    sparseNodeLower CertificateS (qLo 21) 1 posHornerWeights =
       (cell 20).p.toNat ∧
    sparseNodeUpper CertificateS (qHi 20) 9 negHornerWeights =
       (cell 20).n.toNat := by
  have hl : qLo 21 = 2843286707922621325608058142755493 := by decide
  have hu : qHi 20 = 7476397659633226221340119400202765 := by decide
  rw [hl,hu]
  exact ⟨GPT6ShortGrid.coarse_panel_20_positive_integer_exact,
         GPT6ShortGrid.coarse_panel_20_negative_integer_exact⟩

theorem all_horner (i:ℕ) (hi:i<21) :
   sparseNodeLower CertificateS (qLo (i+1)) 1 posHornerWeights =
       (cell i).p.toNat ∧
   sparseNodeUpper CertificateS (qHi i) 9 negHornerWeights =
       (cell i).n.toNat := by
  interval_cases i
  · exact horner_00
  · exact horner_01
  · exact horner_02
  · exact horner_03
  · exact horner_04
  · exact horner_05
  · exact horner_06
  · exact horner_07
  · exact horner_08
  · exact horner_09
  · exact horner_10
  · exact horner_11
  · exact horner_12
  · exact horner_13
  · exact horner_14
  · exact horner_15
  · exact horner_16
  · exact horner_17
  · exact horner_18
  · exact horner_19
  · exact horner_20

theorem all_node_q (i:ℕ) (hi:i≤21) :
    ((qLo i:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (node i) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node i) ≤
       ((qHi i:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  interval_cases i
  · exact node_q_00
  · exact node_q_01
  · exact node_q_02
  · exact node_q_03
  · exact node_q_04
  · exact node_q_05
  · exact node_q_06
  · exact node_q_07
  · exact node_q_08
  · exact node_q_09
  · exact node_q_10
  · exact node_q_11
  · exact node_q_12
  · exact node_q_13
  · exact node_q_14
  · exact node_q_15
  · exact node_q_16
  · exact node_q_17
  · exact node_q_18
  · exact node_q_19
  · exact node_q_20
  · exact node_q_21

theorem p_n_nonneg (i:ℕ) (hi:i<21) :
    0 ≤ (cell i).p ∧ 0 ≤ (cell i).n := by
  interval_cases i <;> decide

#print axioms all_horner
#print axioms all_node_q
#print axioms p_n_nonneg
end GPT6Adaptive21
