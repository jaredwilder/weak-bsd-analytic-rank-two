import WholePrime
/-! Normal convergence of the higher-prime-power tail across s=1. -/
namespace Campaign3Inverse
open Complex Filter
open scoped BigOperators Topology

noncomputable def openTailMajorant (pk : Nat.Primes × ℕ) : ℝ :=
  16 * ((pk.1:ℕ):ℝ)^(-9/8:ℝ) * ((2:ℝ)^(-5/12:ℝ))^pk.2

theorem open_tail_majorant_summable : Summable openTailMajorant := by
  have hp : Summable (fun p : Nat.Primes => 16*((p:ℕ):ℝ)^(-9/8:ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-9/8:ℝ) < -1)).mul_left 16).comp_injective Subtype.val_injective
  have hk : Summable (fun k : ℕ => ((2:ℝ)^(-5/12:ℝ))^k) :=
    summable_geometric_of_lt_one (by positivity) (by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
        (by norm_num : (-5/12:ℝ)<0)
      simpa using h)
  apply (summable_prod_of_nonneg (f := openTailMajorant)
    (fun pk => by unfold openTailMajorant; positivity)).mpr
  constructor
  · intro p
    simpa [openTailMajorant] using hk.mul_left (16*((p:ℕ):ℝ)^(-9/8:ℝ))
  · have hh : (fun p : Nat.Primes => ∑' k : ℕ, openTailMajorant (p,k)) =
      fun p : Nat.Primes => (16*((p:ℕ):ℝ)^(-9/8:ℝ))*(∑' k : ℕ, ((2:ℝ)^(-5/12:ℝ))^k) := by
      funext p
      simp only [openTailMajorant,tsum_mul_left]
    rw [hh]
    exact hp.mul_right _

theorem open_tail_majorized (E : WeierstrassCurve ℚ) (pk : Nat.Primes × ℕ)
    (s : ℂ) (hs : 11/12 ≤ s.re) :
    ‖LSeries.term (Mangoldt E) s ((pk.1:ℕ)^(pk.2+3))‖ ≤ openTailMajorant pk := by
  let p : ℕ := pk.1
  let k := pk.2
  have hp : p.Prime := pk.1.2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (p:ℝ)^(-5/12:ℝ) ≤ (2:ℝ)^(-5/12:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  have hl := Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/8)
  have hbase : 2*Real.log p*((p:ℝ)^(-5/12:ℝ))^3 ≤ 16*(p:ℝ)^(-9/8:ℝ) := by
    rw [← Real.rpow_mul_natCast hp0.le]
    norm_num
    calc
      _ ≤ 2*((p:ℝ)^(1/8:ℝ)/(1/8:ℝ))*(p:ℝ)^(-5/4:ℝ) := by gcongr <;> linarith
      _ = _ := by
        rw [show 2*((p:ℝ)^(1/8:ℝ)/(1/8:ℝ))*(p:ℝ)^(-5/4:ℝ) =
          16*((p:ℝ)^(1/8:ℝ)*(p:ℝ)^(-5/4:ℝ)) by ring,
          ← Real.rpow_add hp0]
        norm_num
  have hp0' : 0 < (11/12:ℝ) := by norm_num
  change ‖LSeries.term (Mangoldt E) s (p^(k+3))‖ ≤ _
  calc
    _ ≤ ‖LSeries.term (Mangoldt E) ((11/12:ℝ):ℂ) (p^(k+3))‖ :=
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) _
    _ ≤ (2*Real.log p*(Real.sqrt p)^(k+3))/((p:ℝ)^(k+3))^(11/12:ℝ) := by
      rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),norm_div,
        Complex.norm_natCast_cpow_of_pos (pow_pos hp.pos _),ofReal_re,Nat.cast_pow]
      exact div_le_div_of_nonneg_right (sharp_mangoldt E p (k+3) hp (by omega)) (by positivity)
    _ = 2*Real.log p*((p:ℝ)^(-5/12:ℝ))^(k+3) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp0.le,← Real.rpow_natCast_mul hp0.le,
        mul_div_assoc,← Real.rpow_sub hp0,← Real.rpow_mul_natCast hp0.le]
      congr 2
      ring
    _ = (2*Real.log p*((p:ℝ)^(-5/12:ℝ))^3)*((p:ℝ)^(-5/12:ℝ))^k := by
      rw [pow_add]
      ring
    _ ≤ openTailMajorant pk := by
      unfold openTailMajorant
      change _ ≤ 16*(p:ℝ)^(-9/8:ℝ)*((2:ℝ)^(-5/12:ℝ))^k
      exact mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hq _) (by positivity) (by positivity)

theorem higher_tail_analytic (E : WeierstrassCurve ℚ) (s : ℂ) (hs : 11/12 < s.re) :
    AnalyticAt ℂ (HigherPart E) s := by
  let U : Set ℂ := {z | 11/12 < z.re}
  have hu : IsOpen U := Complex.isOpen_re_gt _
  have hd : DifferentiableOn ℂ (HigherPart E) U := by
    unfold HigherPart
    apply differentiableOn_tsum_of_summable_norm open_tail_majorant_summable _ hu
    · intro pk z hz
      exact open_tail_majorized E pk z (le_of_lt hz)
    · intro pk z hz
      exact (LSeries.hasDerivAt_term _ _ _).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd hu s hs

#print axioms open_tail_majorant_summable
#print axioms open_tail_majorized
#print axioms higher_tail_analytic
end Campaign3Inverse
