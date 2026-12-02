import FearlessCorrectedModularity
import FearlessUniversalMellin
import FearlessSquarefreeMoments
import GPT62EulerZero
/-! Global cusp-form to actual elliptic heat-kernel bridge, without assuming
a rank formula or a self-dual functional equation. -/
namespace FearlessUniversalCuspHeat
open Complex UpperHalfPlane ModularFormClass CongruenceSubgroup Filter Set MeasureTheory Asymptotics
open scoped Real ModularForm CongruenceSubgroup Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable (E : WeierstrassCurve ℚ) (N : ℕ) [NeZero N]
variable (f : CuspForm (Gamma0 N) 2)
variable (hm : ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))

noncomputable def P : WeakFEPair ℂ := ModularForm.weakFEPair (by norm_num : (0:ℤ)<2) f

theorem pair_zero : (P N f).f₀=0 ∧ (P N f).g₀=0 := by
  have h := CuspForm.isStrongFEPair (by norm_num : (0:ℤ)<2) f
  exact ⟨h.hf₀,h.hg₀⟩

include hm in
theorem heat_eq_cusp (t : ℝ) (ht : 0<t) :
    FearlessUniversalMellin.heat E (2*Real.pi) t = (P N f).f t := by
  have hw : (Gamma0 N).strictWidthInfty = 1 := strictWidthInfty_Gamma0 N
  have hh : (1:ℝ) ∈ (Gamma0 N).strictPeriods := by
    rw [← hw]
    exact (Gamma0 N).strictWidthInfty_mem_strictPeriods
  have h := ModularForm.hasSum_qExpansion f (by norm_num : (0:ℝ)<1) hh (ofComplex (Complex.I*t))
  have hz : (qExpansion 1 f).coeff 0 = 0 := CuspFormClass.qExpansion_coeff_zero f (by norm_num) hh
  have hsum := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq,hz,zero_mul,zero_add] at hsum
  unfold FearlessUniversalMellin.heat P
  change _ = f (ofComplex (Complex.I*t))
  rw [hsum]
  apply tsum_congr
  intro k
  rw [hm]
  congr 1
  simp [Function.Periodic.qParam,ofComplex_apply_eq_ite,ht,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]

include hm in
theorem rapid : FearlessJet.Rapid (FearlessUniversalMellin.heat E (2*Real.pi)) := by
  obtain ⟨h0,hg⟩ := pair_zero N f
  exact FearlessSquarefreeMoments.rapid_congr_positive _ _
    (FearlessClaudeJet.pair_rapid (P N f) h0 hg) (fun t ht => (heat_eq_cusp E N f hm t ht).symm)

theorem corrected_full_match (hf : FearlessCorrectedModularity.CorrectEigenform E N f) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have hh : (1:ℝ) ∈ (Gamma0 N).strictPeriods := by
      rw [← strictWidthInfty_Gamma0 (N:=N)]
      exact (Gamma0 N).strictWidthInfty_mem_strictPeriods
    rw [CuspFormClass.qExpansion_coeff_zero f (by norm_num) hh]
    simp
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact FearlessCorrectedModularity.corrected_prime_powers E N f hf p k hp
  | coprime a b ha hb hcop haeq hbeq =>
    have h := hf.2.1 a b hcop
    change (qExpansion 1 f).coeff (a*b) = (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b at h
    rw [h,haeq (by omega),hbeq (by omega),(GPT62RationalEulerMult.elliptic_euler_mult E).map_mul_of_coprime hcop,Int.cast_mul]

theorem global_rapid_of_modularity (h : FearlessCorrectedModularity.CorrectModularity) :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], FearlessJet.Rapid (FearlessUniversalMellin.heat E (2*Real.pi)) := by
  intro E hE
  obtain ⟨N,f,hN,hf⟩ := h E
  letI : NeZero N := ⟨hN.ne'⟩
  exact rapid E N f (corrected_full_match E N f hf)

#print axioms heat_eq_cusp
#print axioms rapid
#print axioms corrected_full_match
#print axioms global_rapid_of_modularity
end FearlessUniversalCuspHeat
