import Roots
/-! Absolutely summable majorant for all higher prime powers, uniformly
on the entire half-plane Re(s) ≥ 1. -/
namespace Campaign3Inverse
open Complex Filter
open scoped BigOperators Topology

noncomputable def tailMajorant (pk : Nat.Primes × ℕ) : ℝ :=
  8 * ((pk.1:ℕ):ℝ)^(-5/4:ℝ) * (3/4:ℝ)^pk.2

theorem tail_majorant_summable : Summable tailMajorant := by
  have hp : Summable (fun p : Nat.Primes => 8*((p:ℕ):ℝ)^(-5/4:ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-5/4:ℝ) < -1)).mul_left 8).comp_injective Subtype.val_injective
  have hk : Summable (fun k : ℕ => (3/4:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply (summable_prod_of_nonneg (f := tailMajorant) (fun pk => by unfold tailMajorant; positivity)).mpr
  constructor
  · intro p
    simpa [tailMajorant] using hk.mul_left (8*((p:ℕ):ℝ)^(-5/4:ℝ))
  · have hh : (fun p : Nat.Primes => ∑' k : ℕ, tailMajorant (p,k)) =
      fun p : Nat.Primes => (8*((p:ℕ):ℝ)^(-5/4:ℝ))*(∑' k : ℕ, (3/4:ℝ)^k) := by
      funext p
      simp only [tailMajorant,tsum_mul_left]
    rw [hh]
    exact hp.mul_right _

theorem local_tail_majorized (E : WeierstrassCurve ℚ) (pk : Nat.Primes × ℕ)
    (s : ℂ) (hs : 1 ≤ s.re) :
    ‖LSeries.term (Mangoldt E) s ((pk.1:ℕ)^(pk.2+3))‖ ≤ tailMajorant pk := by
  let p : ℕ := pk.1
  let k := pk.2
  have hp : p.Prime := pk.1.2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : (Real.sqrt p)^2 = (p:ℝ) := Real.sq_sqrt hp0.le
  have hq : (Real.sqrt p)⁻¹ ≤ 3/4 := by
    rw [inv_eq_one_div,div_le_iff₀ hsqrt]
    have hh := Real.sqrt_nonneg (p:ℝ)
    nlinarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ (p:ℝ))
  have hl := Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/4)
  have he : (Real.sqrt p)⁻¹^3 = (p:ℝ)^(-3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hp0.le,← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hbase : 2*Real.log p*(Real.sqrt p)⁻¹^3 ≤ 8*(p:ℝ)^(-5/4:ℝ) := by
    rw [he]
    calc
      _ ≤ 2*((p:ℝ)^(1/4:ℝ)/(1/4:ℝ))*(p:ℝ)^(-3/2:ℝ) := by gcongr
      _ = _ := by
        rw [show 2*((p:ℝ)^(1/4:ℝ)/(1/4:ℝ))*(p:ℝ)^(-3/2:ℝ) =
          8*((p:ℝ)^(1/4:ℝ)*(p:ℝ)^(-3/2:ℝ)) by ring,
          ← Real.rpow_add hp0]
        norm_num
  change ‖LSeries.term (Mangoldt E) s (p^(k+3))‖ ≤ _
  calc
    _ ≤ ‖LSeries.term (Mangoldt E) (1:ℂ) (p^(k+3))‖ :=
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) _
    _ ≤ (2*Real.log p*(Real.sqrt p)^(k+3))/(p:ℝ)^(k+3) := by
      rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),norm_div,cpow_one,
        Complex.norm_natCast,Nat.cast_pow]
      exact div_le_div_of_nonneg_right (sharp_mangoldt E p (k+3) hp (by omega)) (by positivity)
    _ = 2*Real.log p*(Real.sqrt p)⁻¹^(k+3) := by
      have hd : (p:ℝ)^(k+3) = (Real.sqrt p)^(k+3)*(Real.sqrt p)^(k+3) := by
        rw [← mul_pow,← pow_two,hsq]
      rw [hd,inv_pow]
      field_simp
    _ = (2*Real.log p*(Real.sqrt p)⁻¹^3)*(Real.sqrt p)⁻¹^k := by
      rw [pow_add]
      ring
    _ ≤ tailMajorant pk := by
      unfold tailMajorant
      change _ ≤ 8*(p:ℝ)^(-5/4:ℝ)*(3/4:ℝ)^k
      exact mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hq _) (by positivity) (by positivity)

theorem higher_tail_summable (E : WeierstrassCurve ℚ) (s : ℂ) (hs : 1 ≤ s.re) :
    Summable (fun pk : Nat.Primes × ℕ =>
      LSeries.term (Mangoldt E) s ((pk.1:ℕ)^(pk.2+3))) :=
  Summable.of_norm_bounded tail_majorant_summable (fun pk => local_tail_majorized E pk s hs)

#print axioms tail_majorant_summable
#print axioms local_tail_majorized
#print axioms higher_tail_summable
end Campaign3Inverse
