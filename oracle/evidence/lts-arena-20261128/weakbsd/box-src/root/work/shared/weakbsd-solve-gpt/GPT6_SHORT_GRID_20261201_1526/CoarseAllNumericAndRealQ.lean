import CMHornerData
import CoarseWitness21
import CoarseQReal_00
import CoarseQReal_01
import CoarseQReal_02
import CoarseQReal_03
import CoarseQReal_04
import CoarseQReal_05
import CoarseQReal_06
import CoarseQReal_07
import CoarseQReal_08
import CoarseQReal_09
import CoarseQReal_10
import CoarseQReal_11
import CoarseQReal_12
import CoarseQReal_13
import CoarseQReal_14
import CoarseQReal_15
import CoarseQReal_16
import CoarseQReal_17
import CoarseQReal_18
import CoarseQReal_19
import CoarseQReal_20
/-! All 21 TRUE real q bounds and EXACT original positive/negative
integer Horner receipts in a single fully checked theorem. -/
namespace GPT6ShortGrid
open GPT6Adaptive21
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def coarseRightQLower (k:ℕ) : ℕ :=
  ([99880670748856874521497234295391326,99756732796057614450753277909527284,99559790065947479260020634006497759,99264437136388920294054016774865478,98842555032196903895992220890824817,98216277492425795368248885623793234,97361004815951008633786651294688737,96178767464254116049842348863151011,94587324521808643039692080038479752,92359907450624474372605706524539409,89468169474381151412141425480640538,85304273844392202196800398319009186,79691002530812104864828334711257180,71367320563122233783814488099421063,60577005727294384970217204781314870,47481108150406943686307729371379368,34513747106040192960895344150322809,23214651932190412706687245504534216,14008750303560857245824882483148221,7476393112184237569832024302228263,2843286707922621325608058142755493]).getD k 0
def coarseLeftQUpper (k:ℕ) : ℕ :=
  ([99957371058716215658864876725519763,99880670776826740273362813121982866,99756732853042191865361547563358227,99559790168963374325891065892693716,99264437308266178990596418435982376,98842555302078113512833001949679057,98216277907013037615846055109609457,97361005426641203352778082814524454,96178768343111429277794433186590575,94587325756263456760781100295592083,92359909172210934016558664614152911,89468171809542117550496239308927868,85304277024355849778641345157434471,79691006773721428800691644694603092,71367326209335690151768076877968497,60577012848756155237910277273387684,47481116444819605185810239149131892,34513755717167555434146515479724836,23214659883393477628769840037569650,14008756761183529906511575601942335,7476397659633226221340119400202765]).getD k 0

theorem all_21_original_signed_numeric_and_real_q_receipts
    (k:ℕ) (hk:k<21) :
    GPT6FixedPoint.sparseNodeLower CertificateS
       (coarseRightQLower k) 1 posHornerWeights =
         (cell k).p.toNat ∧
    GPT6FixedPoint.sparseNodeUpper CertificateS
       (coarseLeftQUpper k) 9 negHornerWeights =
         (cell k).n.toNat ∧
    ((coarseLeftQUpper k:ℝ)/CertificateS ≥
       FearlessSeriesBracket.q FearlessExplicit2605.C (node k)) ∧
    ((coarseRightQLower k:ℝ)/CertificateS ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (node (k+1))) := by
  interval_cases k
  · exact ⟨coarse_panel_00_positive_integer_exact, coarse_panel_00_negative_integer_exact, coarse_panel_00_real_exponential_brackets⟩
  · exact ⟨coarse_panel_01_positive_integer_exact, coarse_panel_01_negative_integer_exact, coarse_panel_01_real_exponential_brackets⟩
  · exact ⟨coarse_panel_02_positive_integer_exact, coarse_panel_02_negative_integer_exact, coarse_panel_02_real_exponential_brackets⟩
  · exact ⟨coarse_panel_03_positive_integer_exact, coarse_panel_03_negative_integer_exact, coarse_panel_03_real_exponential_brackets⟩
  · exact ⟨coarse_panel_04_positive_integer_exact, coarse_panel_04_negative_integer_exact, coarse_panel_04_real_exponential_brackets⟩
  · exact ⟨coarse_panel_05_positive_integer_exact, coarse_panel_05_negative_integer_exact, coarse_panel_05_real_exponential_brackets⟩
  · exact ⟨coarse_panel_06_positive_integer_exact, coarse_panel_06_negative_integer_exact, coarse_panel_06_real_exponential_brackets⟩
  · exact ⟨coarse_panel_07_positive_integer_exact, coarse_panel_07_negative_integer_exact, coarse_panel_07_real_exponential_brackets⟩
  · exact ⟨coarse_panel_08_positive_integer_exact, coarse_panel_08_negative_integer_exact, coarse_panel_08_real_exponential_brackets⟩
  · exact ⟨coarse_panel_09_positive_integer_exact, coarse_panel_09_negative_integer_exact, coarse_panel_09_real_exponential_brackets⟩
  · exact ⟨coarse_panel_10_positive_integer_exact, coarse_panel_10_negative_integer_exact, coarse_panel_10_real_exponential_brackets⟩
  · exact ⟨coarse_panel_11_positive_integer_exact, coarse_panel_11_negative_integer_exact, coarse_panel_11_real_exponential_brackets⟩
  · exact ⟨coarse_panel_12_positive_integer_exact, coarse_panel_12_negative_integer_exact, coarse_panel_12_real_exponential_brackets⟩
  · exact ⟨coarse_panel_13_positive_integer_exact, coarse_panel_13_negative_integer_exact, coarse_panel_13_real_exponential_brackets⟩
  · exact ⟨coarse_panel_14_positive_integer_exact, coarse_panel_14_negative_integer_exact, coarse_panel_14_real_exponential_brackets⟩
  · exact ⟨coarse_panel_15_positive_integer_exact, coarse_panel_15_negative_integer_exact, coarse_panel_15_real_exponential_brackets⟩
  · exact ⟨coarse_panel_16_positive_integer_exact, coarse_panel_16_negative_integer_exact, coarse_panel_16_real_exponential_brackets⟩
  · exact ⟨coarse_panel_17_positive_integer_exact, coarse_panel_17_negative_integer_exact, coarse_panel_17_real_exponential_brackets⟩
  · exact ⟨coarse_panel_18_positive_integer_exact, coarse_panel_18_negative_integer_exact, coarse_panel_18_real_exponential_brackets⟩
  · exact ⟨coarse_panel_19_positive_integer_exact, coarse_panel_19_negative_integer_exact, coarse_panel_19_real_exponential_brackets⟩
  · exact ⟨coarse_panel_20_positive_integer_exact, coarse_panel_20_negative_integer_exact, coarse_panel_20_real_exponential_brackets⟩
#print axioms all_21_original_signed_numeric_and_real_q_receipts
end GPT6ShortGrid
