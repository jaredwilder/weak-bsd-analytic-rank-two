import Coarse21BSD
/-! Each of 22 ORIGINAL real q endpoint brackets lifted into the
21-adaptive-panel certificate. All numeric rational values are
independently checked by the existing, compiled real_node_pair_i theorems.
The Python generator cannot create Lean axioms. -/
namespace GPT6Adaptive21
open GPT6WitnessBridge FearlessGridWitness FearlessSquarefreeAnalytic
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def qLowList : List ℕ := [99957371048720478553493042014910196,99880670748856874521497234295391326,99756732796057614450753277909527284,99559790065947479260020634006497759,99264437136388920294054016774865478,98842555032196903895992220890824817,98216277492425795368248885623793234,97361004815951008633786651294688737,96178767464254116049842348863151011,94587324521808643039692080038479752,92359907450624474372605706524539409,89468169474381151412141425480640538,85304273844392202196800398319009186,79691002530812104864828334711257180,71367320563122233783814488099421063,60577005727294384970217204781314870,47481108150406943686307729371379368,34513747106040192960895344150322809,23214651932190412706687245504534216,14008750303560857245824882483148221,7476393112184237569832024302228263,2843286707922621325608058142755493]
def qHighList : List ℕ := [99957371058716215658864876725519763,99880670776826740273362813121982866,99756732853042191865361547563358227,99559790168963374325891065892693716,99264437308266178990596418435982376,98842555302078113512833001949679057,98216277907013037615846055109609457,97361005426641203352778082814524454,96178768343111429277794433186590575,94587325756263456760781100295592083,92359909172210934016558664614152911,89468171809542117550496239308927868,85304277024355849778641345157434471,79691006773721428800691644694603092,71367326209335690151768076877968497,60577012848756155237910277273387684,47481116444819605185810239149131892,34513755717167555434146515479724836,23214659883393477628769840037569650,14008756761183529906511575601942335,7476397659633226221340119400202765,2843289082023449468856112212453686]
def qLo (k:ℕ) : ℕ := qLowList.getD k 0
def qHi (k:ℕ) : ℕ := qHighList.getD k 0

theorem qS_pos : (0:ℝ)<(FearlessGridWitness.S:ℝ) := by norm_num [FearlessGridWitness.S]

theorem node_q_00 :
    ((qLo 0:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 0) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 0) ≤
      ((qHi 0:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 0 = 0 := by decide
  have hlo : qLo 0 = 99957371048720478553493042014910196 := by decide
  have hhi : qHi 0 = 99957371058716215658864876725519763 := by decide
  rw [hlo, hhi]
  change ((99957371048720478553493042014910196:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 0)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 0)) ≤
    ((99957371058716215658864876725519763:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_000).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_00

theorem node_q_01 :
    ((qLo 1:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 1) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 1) ≤
      ((qHi 1:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 1 = 52 := by decide
  have hlo : qLo 1 = 99880670748856874521497234295391326 := by decide
  have hhi : qHi 1 = 99880670776826740273362813121982866 := by decide
  rw [hlo, hhi]
  change ((99880670748856874521497234295391326:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 1)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 1)) ≤
    ((99880670776826740273362813121982866:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_052).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_01

theorem node_q_02 :
    ((qLo 2:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 2) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 2) ≤
      ((qHi 2:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 2 = 88 := by decide
  have hlo : qLo 2 = 99756732796057614450753277909527284 := by decide
  have hhi : qHi 2 = 99756732853042191865361547563358227 := by decide
  rw [hlo, hhi]
  change ((99756732796057614450753277909527284:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 2)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 2)) ≤
    ((99756732853042191865361547563358227:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_088).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_02

theorem node_q_03 :
    ((qLo 3:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 3) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 3) ≤
      ((qHi 3:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 3 = 118 := by decide
  have hlo : qLo 3 = 99559790065947479260020634006497759 := by decide
  have hhi : qHi 3 = 99559790168963374325891065892693716 := by decide
  rw [hlo, hhi]
  change ((99559790065947479260020634006497759:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 3)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 3)) ≤
    ((99559790168963374325891065892693716:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_118).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_03

theorem node_q_04 :
    ((qLo 4:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 4) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 4) ≤
      ((qHi 4:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 4 = 144 := by decide
  have hlo : qLo 4 = 99264437136388920294054016774865478 := by decide
  have hhi : qHi 4 = 99264437308266178990596418435982376 := by decide
  rw [hlo, hhi]
  change ((99264437136388920294054016774865478:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 4)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 4)) ≤
    ((99264437308266178990596418435982376:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_144).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_04

theorem node_q_05 :
    ((qLo 5:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 5) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 5) ≤
      ((qHi 5:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 5 = 167 := by decide
  have hlo : qLo 5 = 98842555032196903895992220890824817 := by decide
  have hhi : qHi 5 = 98842555302078113512833001949679057 := by decide
  rw [hlo, hhi]
  change ((98842555032196903895992220890824817:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 5)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 5)) ≤
    ((98842555302078113512833001949679057:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_167).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_05

theorem node_q_06 :
    ((qLo 6:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 6) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 6) ≤
      ((qHi 6:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 6 = 189 := by decide
  have hlo : qLo 6 = 98216277492425795368248885623793234 := by decide
  have hhi : qHi 6 = 98216277907013037615846055109609457 := by decide
  rw [hlo, hhi]
  change ((98216277492425795368248885623793234:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 6)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 6)) ≤
    ((98216277907013037615846055109609457:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_189).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_06

theorem node_q_07 :
    ((qLo 7:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 7) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 7) ≤
      ((qHi 7:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 7 = 209 := by decide
  have hlo : qLo 7 = 97361004815951008633786651294688737 := by decide
  have hhi : qHi 7 = 97361005426641203352778082814524454 := by decide
  rw [hlo, hhi]
  change ((97361004815951008633786651294688737:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 7)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 7)) ≤
    ((97361005426641203352778082814524454:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_209).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_07

theorem node_q_08 :
    ((qLo 8:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 8) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 8) ≤
      ((qHi 8:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 8 = 228 := by decide
  have hlo : qLo 8 = 96178767464254116049842348863151011 := by decide
  have hhi : qHi 8 = 96178768343111429277794433186590575 := by decide
  rw [hlo, hhi]
  change ((96178767464254116049842348863151011:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 8)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 8)) ≤
    ((96178768343111429277794433186590575:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_228).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_08

theorem node_q_09 :
    ((qLo 9:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 9) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 9) ≤
      ((qHi 9:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 9 = 246 := by decide
  have hlo : qLo 9 = 94587324521808643039692080038479752 := by decide
  have hhi : qHi 9 = 94587325756263456760781100295592083 := by decide
  rw [hlo, hhi]
  change ((94587324521808643039692080038479752:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 9)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 9)) ≤
    ((94587325756263456760781100295592083:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_246).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_09

theorem node_q_10 :
    ((qLo 10:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 10) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 10) ≤
      ((qHi 10:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 10 = 264 := by decide
  have hlo : qLo 10 = 92359907450624474372605706524539409 := by decide
  have hhi : qHi 10 = 92359909172210934016558664614152911 := by decide
  rw [hlo, hhi]
  change ((92359907450624474372605706524539409:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 10)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 10)) ≤
    ((92359909172210934016558664614152911:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_264).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_10

theorem node_q_11 :
    ((qLo 11:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 11) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 11) ≤
      ((qHi 11:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 11 = 281 := by decide
  have hlo : qLo 11 = 89468169474381151412141425480640538 := by decide
  have hhi : qHi 11 = 89468171809542117550496239308927868 := by decide
  rw [hlo, hhi]
  change ((89468169474381151412141425480640538:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 11)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 11)) ≤
    ((89468171809542117550496239308927868:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_281).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_11

theorem node_q_12 :
    ((qLo 12:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 12) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 12) ≤
      ((qHi 12:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 12 = 299 := by decide
  have hlo : qLo 12 = 85304273844392202196800398319009186 := by decide
  have hhi : qHi 12 = 85304277024355849778641345157434471 := by decide
  rw [hlo, hhi]
  change ((85304273844392202196800398319009186:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 12)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 12)) ≤
    ((85304277024355849778641345157434471:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_299).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_12

theorem node_q_13 :
    ((qLo 13:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 13) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 13) ≤
      ((qHi 13:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 13 = 317 := by decide
  have hlo : qLo 13 = 79691002530812104864828334711257180 := by decide
  have hhi : qHi 13 = 79691006773721428800691644694603092 := by decide
  rw [hlo, hhi]
  change ((79691002530812104864828334711257180:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 13)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 13)) ≤
    ((79691006773721428800691644694603092:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_317).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_13

theorem node_q_14 :
    ((qLo 14:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 14) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 14) ≤
      ((qHi 14:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 14 = 337 := by decide
  have hlo : qLo 14 = 71367320563122233783814488099421063 := by decide
  have hhi : qHi 14 = 71367326209335690151768076877968497 := by decide
  rw [hlo, hhi]
  change ((71367320563122233783814488099421063:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 14)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 14)) ≤
    ((71367326209335690151768076877968497:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_337).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_14

theorem node_q_15 :
    ((qLo 15:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 15) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 15) ≤
      ((qHi 15:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 15 = 357 := by decide
  have hlo : qLo 15 = 60577005727294384970217204781314870 := by decide
  have hhi : qHi 15 = 60577012848756155237910277273387684 := by decide
  rw [hlo, hhi]
  change ((60577005727294384970217204781314870:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 15)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 15)) ≤
    ((60577012848756155237910277273387684:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_357).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_15

theorem node_q_16 :
    ((qLo 16:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 16) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 16) ≤
      ((qHi 16:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 16 = 377 := by decide
  have hlo : qLo 16 = 47481108150406943686307729371379368 := by decide
  have hhi : qHi 16 = 47481116444819605185810239149131892 := by decide
  rw [hlo, hhi]
  change ((47481108150406943686307729371379368:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 16)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 16)) ≤
    ((47481116444819605185810239149131892:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_377).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_16

theorem node_q_17 :
    ((qLo 17:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 17) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 17) ≤
      ((qHi 17:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 17 = 395 := by decide
  have hlo : qLo 17 = 34513747106040192960895344150322809 := by decide
  have hhi : qHi 17 = 34513755717167555434146515479724836 := by decide
  rw [hlo, hhi]
  change ((34513747106040192960895344150322809:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 17)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 17)) ≤
    ((34513755717167555434146515479724836:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_395).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_17

theorem node_q_18 :
    ((qLo 18:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 18) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 18) ≤
      ((qHi 18:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 18 = 411 := by decide
  have hlo : qLo 18 = 23214651932190412706687245504534216 := by decide
  have hhi : qHi 18 = 23214659883393477628769840037569650 := by decide
  rw [hlo, hhi]
  change ((23214651932190412706687245504534216:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 18)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 18)) ≤
    ((23214659883393477628769840037569650:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_411).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_18

theorem node_q_19 :
    ((qLo 19:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 19) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 19) ≤
      ((qHi 19:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 19 = 426 := by decide
  have hlo : qLo 19 = 14008750303560857245824882483148221 := by decide
  have hhi : qHi 19 = 14008756761183529906511575601942335 := by decide
  rw [hlo, hhi]
  change ((14008750303560857245824882483148221:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 19)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 19)) ≤
    ((14008756761183529906511575601942335:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_426).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_19

theorem node_q_20 :
    ((qLo 20:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 20) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 20) ≤
      ((qHi 20:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 20 = 440 := by decide
  have hlo : qLo 20 = 7476393112184237569832024302228263 := by decide
  have hhi : qHi 20 = 7476397659633226221340119400202765 := by decide
  rw [hlo, hhi]
  change ((7476393112184237569832024302228263:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 20)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 20)) ≤
    ((7476397659633226221340119400202765:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_440).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_20

theorem node_q_21 :
    ((qLo 21:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (node 21) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 21) ≤
      ((qHi 21:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx : idx 21 = 456 := by decide
  have hlo : qLo 21 = 2843286707922621325608058142755493 := by decide
  have hhi : qHi 21 = 2843289082023449468856112212453686 := by decide
  rw [hlo, hhi]
  change ((2843286707922621325608058142755493:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 21)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (idx 21)) ≤
    ((2843289082023449468856112212453686:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hidx]
  have h := (GPT6WitnessBridge.real_node_pair_456).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]

#print axioms node_q_21

end GPT6Adaptive21
