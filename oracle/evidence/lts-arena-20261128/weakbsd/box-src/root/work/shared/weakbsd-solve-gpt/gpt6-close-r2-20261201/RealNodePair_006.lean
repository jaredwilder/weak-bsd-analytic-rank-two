import GridOriginalIndex
import LogReceipt_006
import ExpReceipt_006
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 6, nodes 48 through 55.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_048_value :
    gridNode 48 = (((258707038549942848317386327869402084/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 48
       (certifiedNodeIntegers.getD 617 0) =
       258707038549942848317386327869402084 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_048 :
    (85880023241422469262591409044563100:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 48))^3 ∧
    (Real.log (gridNode 48))^3 ≤
        (85880023241422469262591461055456499:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99889753205901227934583183238804541/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 48) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 48) ≤
        (((99889753231743410171309326652019055/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_048_value]
  have hL := validLogNode_sound (258707038549942848317386327869402084/100000000000000000000000000000000000:ℚ) 1 85880023241422469262591409044563100 85880023241422469262591461055456499
    FearlessGridWitness.S log_receipt_node_048
  have hE := exp_actual_node_048
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_049_value :
    gridNode 49 = (((263881179320941705283734054426790125/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 49
       (certifiedNodeIntegers.getD 617 0) =
       263881179320941705283734054426790125 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_049 :
    (91360124189182871150486624773541567:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 49))^3 ∧
    (Real.log (gridNode 49))^3 ≤
        (91360124189182871150486678974129696:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99887549510210249347848581605585416/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 49) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 49) ≤
        (((99887549536568693715559563910055525/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_049_value]
  have hL := validLogNode_sound (263881179320941705283734054426790125/100000000000000000000000000000000000:ℚ) 1 91360124189182871150486624773541567 91360124189182871150486678974129696
    FearlessGridWitness.S log_receipt_node_049
  have hE := exp_actual_node_049
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_050_value :
    gridNode 50 = (((269158802907360539389408735515325927/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 50
       (certifiedNodeIntegers.getD 617 0) =
       269158802907360539389408735515325927 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_050 :
    (97068530320256516364872019579734001:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 50))^3 ∧
    (Real.log (gridNode 50))^3 ≤
        (97068530320256516364872076015165206:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99885301790690002386602214977692407/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 50) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 50) ≤
        (((99885301817575010648242940403088304/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_050_value]
  have hL := validLogNode_sound (269158802907360539389408735515325927/100000000000000000000000000000000000:ℚ) 1 97068530320256516364872019579734001 97068530320256516364872076015165206
    FearlessGridWitness.S log_receipt_node_050
  have hE := exp_actual_node_050
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_051_value :
    gridNode 51 = (((274541978965507750177196910225632445/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 51
       (certifiedNodeIntegers.getD 617 0) =
       274541978965507750177196910225632445 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_051 :
    (103009900924098777218533107322775975:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 51))^3 ∧
    (Real.log (gridNode 51))^3 ≤
        (103009900924098777218533166038198601:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99883009168886144839038495055675649/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 51) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 51) ≤
        (((99883009196308223845058708698817768/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_051_value]
  have hL := validLogNode_sound (274541978965507750177196910225632445/100000000000000000000000000000000000:ℚ) 1 103009900924098777218533107322775975 103009900924098777218533166038198601
    FearlessGridWitness.S log_receipt_node_051
  have hE := exp_actual_node_051
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_052_value :
    gridNode 52 = (((280032818544817905180740848430145093/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 52
       (certifiedNodeIntegers.getD 617 0) =
       280032818544817905180740848430145093 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_052 :
    (109188895290165026024255401862303063:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 52))^3 ∧
    (Real.log (gridNode 52))^3 ≤
        (109188895290165026024255462902865455:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99880670748856874521497234295391326/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 52) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 52) ≤
        (((99880670776826740273362813121982866/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_052_value]
  have hL := validLogNode_sound (280032818544817905180740848430145093/100000000000000000000000000000000000:ℚ) 1 109188895290165026024255401862303063 109188895290165026024255462902865455
    FearlessGridWitness.S log_receipt_node_052
  have hE := exp_actual_node_052
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_053_value :
    gridNode 53 = (((285633474915714263284355665398747994/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 53
       (certifiedNodeIntegers.getD 617 0) =
       285633474915714263284355665398747994 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_053 :
    (115610172707910635094824417057950838:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 53))^3 ∧
    (Real.log (gridNode 53))^3 ≤
        (115610172707910635094824480468801339:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99878285616826473415260222750411600/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 53) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 53) ≤
        (((99878285645355055208692930914741454/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_053_value]
  have hL := validLogNode_sound (285633474915714263284355665398747994/100000000000000000000000000000000000:ℚ) 1 115610172707910635094824417057950838 115610172707910635094824480468801339
    FearlessGridWitness.S log_receipt_node_053
  have hE := exp_actual_node_053
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_054_value :
    gridNode 54 = (((291346144414028548550042778706722953/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 54
       (certifiedNodeIntegers.getD 617 0) =
       291346144414028548550042778706722953 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_054 :
    (122278392466790976743025666769354869:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 54))^3 ∧
    (Real.log (gridNode 54))^3 ≤
        (122278392466790976743025732595641826:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99875852840832055468392635623589518/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 54) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 54) ≤
        (((99875852869930500117870814951116603/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_054_value]
  have hL := validLogNode_sound (291346144414028548550042778706722953/100000000000000000000000000000000000:ℚ) 1 122278392466790976743025666769354869 122278392466790976743025732595641826
    FearlessGridWitness.S log_receipt_node_054
  have hE := exp_actual_node_054
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_055_value :
    gridNode 55 = (((297173067302309119521043634280857412/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 55
       (certifiedNodeIntegers.getD 617 0) =
       297173067302309119521043634280857412 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_055 :
    (129198213856261423281644664856150731:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 55))^3 ∧
    (Real.log (gridNode 55))^3 ≤
        (129198213856261423281644733143022489:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99873371470363387483918461044689326/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 55) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 55) ≤
        (((99873371500043063629999279698815049/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_055_value]
  have hL := validLogNode_sound (297173067302309119521043634280857412/100000000000000000000000000000000000:ℚ) 1 129198213856261423281644664856150731 129198213856261423281644733143022489
    FearlessGridWitness.S log_receipt_node_055
  have hE := exp_actual_node_055
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_048
#print axioms real_node_pair_049
#print axioms real_node_pair_050
#print axioms real_node_pair_051
#print axioms real_node_pair_052
#print axioms real_node_pair_053
#print axioms real_node_pair_054
#print axioms real_node_pair_055
end GPT6WitnessBridge
