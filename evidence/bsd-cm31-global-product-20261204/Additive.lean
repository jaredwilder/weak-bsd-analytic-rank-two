import AllGood
namespace BSDExcept
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing WithZero
noncomputable section
set_option maxHeartbeats 6000000
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]
local notation "v" => HeightOneSpectrum.valuation K (maximalIdeal R)

theorem no_good_of_disc (W:WeierstrassCurve K) (m:ℤ)
    (hΔ:v W.Δ=exp m) (hm:¬ (12:ℤ) ∣ m) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  let C:= (W.exists_isMinimal R).choose
  have hh:=h.goodReduction
  change v (C • W).Δ=1 at hh
  rw [variableChange_Δ,map_mul,map_pow,hΔ] at hh
  have hn : v (↑(C.u⁻¹):K) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide:(12:ℕ)≠0),zero_mul] at hh
    exact zero_ne_one hh
  rw [←WithZero.exp_log hn,←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero] at hh
  have he:=WithZero.exp_injective hh
  apply hm
  refine ⟨-log (v (↑(C.u⁻¹):K)),?_⟩
  simp at he
  omega

theorem cm_c4_relation (n:K) :
    (BSDLift.curve n).c₄^3=1728*(BSDLift.curve n).Δ := by
  simp [BSDLift.curve,WeierstrassCurve.c₄,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem no_mult_cm (n:K) :
    ¬ ((BSDLift.curve n).minimal R).HasMultiplicativeReduction R := by
  intro h
  let W:=BSDLift.curve n
  let C:VariableChange K:=(W.exists_isMinimal R).choose
  have he : (C • W).c₄^3=1728*(C • W).Δ := by
    rw [variableChange_c₄,variableChange_Δ]
    rw [mul_pow,cm_c4_relation]
    ring
  have hh:=congrArg (fun x:K=>v x) he
  change v ((C • W).c₄^3)=v (1728*(C • W).Δ) at hh
  rw [map_pow,map_mul] at hh
  have hc:=h.multiplicativeReduction
  have hd:=h.badReduction
  change v (C • W).c₄=1 at hc
  change v (C • W).Δ<1 at hd
  rw [hc,one_pow] at hh
  have h1728 : v (1728:K)≤1 := by
    simpa only [map_ofNat] using HeightOneSpectrum.valuation_le_one (K:=K) (maximalIdeal R) (1728:R)
  have hlt : v (1728:K)*v (C • W).Δ<1 := by
    calc
      _ ≤ 1*v (C • W).Δ := mul_le_mul_of_nonneg_right h1728 zero_le
      _ < 1 := by simpa using hd
  exact (ne_of_lt hlt) hh.symm

theorem cm_additive_poly (n:K) (m:ℤ)
    (hΔ:v (BSDLift.curve n).Δ=exp m) (hm:¬ (12:ℤ) ∣ m) :
    (BSDLift.curve n).localPolynomial R=1 := by
  have hg:=no_good_of_disc R (BSDLift.curve n) m hΔ hm
  have hmul:=no_mult_cm R n
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg hg,if_neg (fun h=>hmul h.toHasMultiplicativeReduction),if_neg hmul]

#print axioms no_good_of_disc
#print axioms no_mult_cm
#print axioms cm_additive_poly
end
end BSDExcept
