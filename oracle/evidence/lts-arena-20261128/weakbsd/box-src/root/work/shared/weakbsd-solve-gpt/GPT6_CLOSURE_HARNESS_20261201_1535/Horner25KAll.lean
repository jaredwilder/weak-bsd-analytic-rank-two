import CoarseHornerAll
import CMHorner25KData
import Adaptive25kWitness
import CMHorner25K_00
import CMHorner25K_01
import CMHorner25K_02
import CMHorner25K_03
import CMHorner25K_04
import CMHorner25K_05
import CMHorner25K_06
import CMHorner25K_07
import CMHorner25K_08
import CMHorner25K_09
import CMHorner25K_10
import CMHorner25K_11
import CMHorner25K_12
import CMHorner25K_13
import CMHorner25K_14
import CMHorner25K_15
import CMHorner25K_16
import CMHorner25K_17
import CMHorner25K_18
import CMHorner25K_19
import CMHorner25K_20
/-! Fully kernel checked aggregate for 42 exact signed Horner results
at K25000, reusing 22 true real original q endpoints.
The coefficient table identity is a SEPARATE open proof obligation. -/
namespace GPT6Fast25K
open GPT6Adaptive21 GPT6FixedPoint
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem horner25_00 :
  sparseNodeLower CertificateS25K (qLo 1) 1 posHornerWeights25K = (newCell 0).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 0) 9 negHornerWeights25K = (newCell 0).n.toNat := by
  have hL : qLo 1 = 99880670748856874521497234295391326 := by decide
  have hU : qHi 0 = 99957371058716215658864876725519763 := by decide
  rw [hL,hU]
  exact ⟨panel25k_00_positive, panel25k_00_negative⟩

theorem horner25_01 :
  sparseNodeLower CertificateS25K (qLo 2) 1 posHornerWeights25K = (newCell 1).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 1) 9 negHornerWeights25K = (newCell 1).n.toNat := by
  have hL : qLo 2 = 99756732796057614450753277909527284 := by decide
  have hU : qHi 1 = 99880670776826740273362813121982866 := by decide
  rw [hL,hU]
  exact ⟨panel25k_01_positive, panel25k_01_negative⟩

theorem horner25_02 :
  sparseNodeLower CertificateS25K (qLo 3) 1 posHornerWeights25K = (newCell 2).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 2) 9 negHornerWeights25K = (newCell 2).n.toNat := by
  have hL : qLo 3 = 99559790065947479260020634006497759 := by decide
  have hU : qHi 2 = 99756732853042191865361547563358227 := by decide
  rw [hL,hU]
  exact ⟨panel25k_02_positive, panel25k_02_negative⟩

theorem horner25_03 :
  sparseNodeLower CertificateS25K (qLo 4) 1 posHornerWeights25K = (newCell 3).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 3) 9 negHornerWeights25K = (newCell 3).n.toNat := by
  have hL : qLo 4 = 99264437136388920294054016774865478 := by decide
  have hU : qHi 3 = 99559790168963374325891065892693716 := by decide
  rw [hL,hU]
  exact ⟨panel25k_03_positive, panel25k_03_negative⟩

theorem horner25_04 :
  sparseNodeLower CertificateS25K (qLo 5) 1 posHornerWeights25K = (newCell 4).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 4) 9 negHornerWeights25K = (newCell 4).n.toNat := by
  have hL : qLo 5 = 98842555032196903895992220890824817 := by decide
  have hU : qHi 4 = 99264437308266178990596418435982376 := by decide
  rw [hL,hU]
  exact ⟨panel25k_04_positive, panel25k_04_negative⟩

theorem horner25_05 :
  sparseNodeLower CertificateS25K (qLo 6) 1 posHornerWeights25K = (newCell 5).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 5) 9 negHornerWeights25K = (newCell 5).n.toNat := by
  have hL : qLo 6 = 98216277492425795368248885623793234 := by decide
  have hU : qHi 5 = 98842555302078113512833001949679057 := by decide
  rw [hL,hU]
  exact ⟨panel25k_05_positive, panel25k_05_negative⟩

theorem horner25_06 :
  sparseNodeLower CertificateS25K (qLo 7) 1 posHornerWeights25K = (newCell 6).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 6) 9 negHornerWeights25K = (newCell 6).n.toNat := by
  have hL : qLo 7 = 97361004815951008633786651294688737 := by decide
  have hU : qHi 6 = 98216277907013037615846055109609457 := by decide
  rw [hL,hU]
  exact ⟨panel25k_06_positive, panel25k_06_negative⟩

theorem horner25_07 :
  sparseNodeLower CertificateS25K (qLo 8) 1 posHornerWeights25K = (newCell 7).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 7) 9 negHornerWeights25K = (newCell 7).n.toNat := by
  have hL : qLo 8 = 96178767464254116049842348863151011 := by decide
  have hU : qHi 7 = 97361005426641203352778082814524454 := by decide
  rw [hL,hU]
  exact ⟨panel25k_07_positive, panel25k_07_negative⟩

theorem horner25_08 :
  sparseNodeLower CertificateS25K (qLo 9) 1 posHornerWeights25K = (newCell 8).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 8) 9 negHornerWeights25K = (newCell 8).n.toNat := by
  have hL : qLo 9 = 94587324521808643039692080038479752 := by decide
  have hU : qHi 8 = 96178768343111429277794433186590575 := by decide
  rw [hL,hU]
  exact ⟨panel25k_08_positive, panel25k_08_negative⟩

theorem horner25_09 :
  sparseNodeLower CertificateS25K (qLo 10) 1 posHornerWeights25K = (newCell 9).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 9) 9 negHornerWeights25K = (newCell 9).n.toNat := by
  have hL : qLo 10 = 92359907450624474372605706524539409 := by decide
  have hU : qHi 9 = 94587325756263456760781100295592083 := by decide
  rw [hL,hU]
  exact ⟨panel25k_09_positive, panel25k_09_negative⟩

theorem horner25_10 :
  sparseNodeLower CertificateS25K (qLo 11) 1 posHornerWeights25K = (newCell 10).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 10) 9 negHornerWeights25K = (newCell 10).n.toNat := by
  have hL : qLo 11 = 89468169474381151412141425480640538 := by decide
  have hU : qHi 10 = 92359909172210934016558664614152911 := by decide
  rw [hL,hU]
  exact ⟨panel25k_10_positive, panel25k_10_negative⟩

theorem horner25_11 :
  sparseNodeLower CertificateS25K (qLo 12) 1 posHornerWeights25K = (newCell 11).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 11) 9 negHornerWeights25K = (newCell 11).n.toNat := by
  have hL : qLo 12 = 85304273844392202196800398319009186 := by decide
  have hU : qHi 11 = 89468171809542117550496239308927868 := by decide
  rw [hL,hU]
  exact ⟨panel25k_11_positive, panel25k_11_negative⟩

theorem horner25_12 :
  sparseNodeLower CertificateS25K (qLo 13) 1 posHornerWeights25K = (newCell 12).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 12) 9 negHornerWeights25K = (newCell 12).n.toNat := by
  have hL : qLo 13 = 79691002530812104864828334711257180 := by decide
  have hU : qHi 12 = 85304277024355849778641345157434471 := by decide
  rw [hL,hU]
  exact ⟨panel25k_12_positive, panel25k_12_negative⟩

theorem horner25_13 :
  sparseNodeLower CertificateS25K (qLo 14) 1 posHornerWeights25K = (newCell 13).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 13) 9 negHornerWeights25K = (newCell 13).n.toNat := by
  have hL : qLo 14 = 71367320563122233783814488099421063 := by decide
  have hU : qHi 13 = 79691006773721428800691644694603092 := by decide
  rw [hL,hU]
  exact ⟨panel25k_13_positive, panel25k_13_negative⟩

theorem horner25_14 :
  sparseNodeLower CertificateS25K (qLo 15) 1 posHornerWeights25K = (newCell 14).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 14) 9 negHornerWeights25K = (newCell 14).n.toNat := by
  have hL : qLo 15 = 60577005727294384970217204781314870 := by decide
  have hU : qHi 14 = 71367326209335690151768076877968497 := by decide
  rw [hL,hU]
  exact ⟨panel25k_14_positive, panel25k_14_negative⟩

theorem horner25_15 :
  sparseNodeLower CertificateS25K (qLo 16) 1 posHornerWeights25K = (newCell 15).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 15) 9 negHornerWeights25K = (newCell 15).n.toNat := by
  have hL : qLo 16 = 47481108150406943686307729371379368 := by decide
  have hU : qHi 15 = 60577012848756155237910277273387684 := by decide
  rw [hL,hU]
  exact ⟨panel25k_15_positive, panel25k_15_negative⟩

theorem horner25_16 :
  sparseNodeLower CertificateS25K (qLo 17) 1 posHornerWeights25K = (newCell 16).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 16) 9 negHornerWeights25K = (newCell 16).n.toNat := by
  have hL : qLo 17 = 34513747106040192960895344150322809 := by decide
  have hU : qHi 16 = 47481116444819605185810239149131892 := by decide
  rw [hL,hU]
  exact ⟨panel25k_16_positive, panel25k_16_negative⟩

theorem horner25_17 :
  sparseNodeLower CertificateS25K (qLo 18) 1 posHornerWeights25K = (newCell 17).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 17) 9 negHornerWeights25K = (newCell 17).n.toNat := by
  have hL : qLo 18 = 23214651932190412706687245504534216 := by decide
  have hU : qHi 17 = 34513755717167555434146515479724836 := by decide
  rw [hL,hU]
  exact ⟨panel25k_17_positive, panel25k_17_negative⟩

theorem horner25_18 :
  sparseNodeLower CertificateS25K (qLo 19) 1 posHornerWeights25K = (newCell 18).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 18) 9 negHornerWeights25K = (newCell 18).n.toNat := by
  have hL : qLo 19 = 14008750303560857245824882483148221 := by decide
  have hU : qHi 18 = 23214659883393477628769840037569650 := by decide
  rw [hL,hU]
  exact ⟨panel25k_18_positive, panel25k_18_negative⟩

theorem horner25_19 :
  sparseNodeLower CertificateS25K (qLo 20) 1 posHornerWeights25K = (newCell 19).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 19) 9 negHornerWeights25K = (newCell 19).n.toNat := by
  have hL : qLo 20 = 7476393112184237569832024302228263 := by decide
  have hU : qHi 19 = 14008756761183529906511575601942335 := by decide
  rw [hL,hU]
  exact ⟨panel25k_19_positive, panel25k_19_negative⟩

theorem horner25_20 :
  sparseNodeLower CertificateS25K (qLo 21) 1 posHornerWeights25K = (newCell 20).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi 20) 9 negHornerWeights25K = (newCell 20).n.toNat := by
  have hL : qLo 21 = 2843286707922621325608058142755493 := by decide
  have hU : qHi 20 = 7476397659633226221340119400202765 := by decide
  rw [hL,hU]
  exact ⟨panel25k_20_positive, panel25k_20_negative⟩

theorem all_horner25 (i : ℕ) (hi : i < 21) :
  sparseNodeLower CertificateS25K (qLo (i+1)) 1 posHornerWeights25K = (newCell i).p.toNat ∧
  sparseNodeUpper CertificateS25K (qHi i) 9 negHornerWeights25K = (newCell i).n.toNat := by
  interval_cases i
  · exact horner25_00
  · exact horner25_01
  · exact horner25_02
  · exact horner25_03
  · exact horner25_04
  · exact horner25_05
  · exact horner25_06
  · exact horner25_07
  · exact horner25_08
  · exact horner25_09
  · exact horner25_10
  · exact horner25_11
  · exact horner25_12
  · exact horner25_13
  · exact horner25_14
  · exact horner25_15
  · exact horner25_16
  · exact horner25_17
  · exact horner25_18
  · exact horner25_19
  · exact horner25_20

#print axioms all_horner25
end GPT6Fast25K
