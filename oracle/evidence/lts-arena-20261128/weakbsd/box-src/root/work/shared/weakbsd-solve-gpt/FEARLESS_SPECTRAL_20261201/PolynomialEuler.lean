import SymRoots
/-! Polynomial local majorants for absolute Euler-product convergence.
The bounded-finite-sum mechanism is adapted from BSDResearch in
GPTAbsoluteConvergenceAudit (carterleffen; original credit preserved). -/
namespace FearlessPolynomialEuler
open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology
set_option maxHeartbeats 10000000
private noncomputable def weight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

private theorem weight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight t f n := by
  unfold weight
  positivity

private def boundedSums (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight t f n ≤ B

private theorem boundedSums_one (t : ℝ) : boundedSums t 1 1 := by
  intro S
  have he (n : ℕ) : weight t 1 n = if n = 1 then 1 else 0 := by
    by_cases h : n = 1 <;> simp [weight, h]
  simp_rw [he]
  simp
  split <;> norm_num

private theorem boundedSums_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : boundedSums t f B) (hg : boundedSums t g D) : boundedSums t (f*g) (B*D) := by
  classical
  intro S
  let H (p : ℕ × ℕ) := weight t f p.1 * weight t g p.2
  have h0 (p) : 0 ≤ H p := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hterm (n : ℕ) : weight t (f*g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    unfold weight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ)^t :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]
        unfold H weight
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ h0 p
    _ = (∑ i ∈ pairs.image Prod.fst, weight t f i) * ∑ j ∈ pairs.image Prod.snd, weight t g j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ weight_nonneg ..)
      (by simpa using hf ∅)

private theorem summable_of_boundedSums (f : ArithmeticFunction ℤ) (s : ℂ) (B : ℝ)
    (hf : boundedSums s.re f B) : LSeriesSummable ((↑) ∘ f) s := by
  have hw := summable_of_sum_le (weight_nonneg s.re f) hf
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply hw.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

private theorem euler_bound_of_stable {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (f : ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hs : ∀ n, ∀ᶠ T : Finset ι in atTop, (∏ v ∈ T, F v) n = f n)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, boundedSums t (F v) (1 + b v)) :
    boundedSums t f (Real.exp (∑' v, b v)) := by
  classical
  have hprod (T : Finset ι) : boundedSums t (∏ v ∈ T, F v) (∏ v ∈ T, (1+b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using boundedSums_one t
    | insert v T hv h => simpa [prod_insert hv] using boundedSums_mul (hbound v) h
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hs n).exists
  calc
    _ = ∑ n ∈ S, weight t (∏ v ∈ T, F v) n :=
      sum_congr rfl fun n hn ↦ by simp only [weight, hT n hn]
    _ ≤ _ := hprod T S
    _ ≤ _ := Real.prod_one_add_le_exp_sum T hb
    _ ≤ _ := Real.exp_le_exp.mpr (hsu.sum_le_tsum T (fun v _ ↦ hb v))


noncomputable def C : ℝ := ∑' k:ℕ, ((k:ℝ)+2)^2*(1/2:ℝ)^k

theorem C_summable : Summable (fun k:ℕ=>((k:ℝ)+2)^2*(1/2:ℝ)^k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2:ℝ)‖<1)
  have hh := ((summable_nat_add_iff 2).mpr h).mul_left (4:ℝ)
  apply hh.congr
  intro k
  push_cast
  rw [pow_add]
  ring

theorem C_nonneg : 0≤C := tsum_nonneg fun _=>by positivity

theorem majorant_summable (r:ℝ) (hr:0≤r) (hr1:r<1) :
    Summable (fun m:ℕ=>((m:ℝ)+1)^2*r^m) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  by_cases hz:r=0
  · subst r
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    simp [show n≠0 by simpa using hn]
  have hh := ((summable_nat_add_iff 1).mpr h).mul_left r⁻¹
  apply hh.congr
  intro n
  push_cast
  rw [pow_succ]
  field_simp [hz] <;> ring

theorem majorant_bound (r:ℝ) (hr:0≤r) (hr2:r≤1/2) :
    (∑' m:ℕ,((m:ℝ)+1)^2*r^m)≤1+C*r := by
  have hr1 : r<1 := by linarith
  rw [(majorant_summable r hr hr1).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_add,one_pow,pow_zero,mul_one]
  simp only [Nat.cast_add,Nat.cast_one]
  simp_rw [show ∀ b:ℕ,(b:ℝ)+1+1=(b:ℝ)+2 by intro b; ring]
  simp_rw [show ∀ b:ℕ,r^(b+1)=r^b*r from fun b=>pow_succ r b, ←mul_assoc]
  rw [tsum_mul_right]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ hr
  unfold C
  have h := ((summable_nat_add_iff 1).mpr (majorant_summable r hr hr1))
  have hs : Summable (fun b:ℕ=>((b:ℝ)+2)^2*r^b) := by
    apply Summable.of_norm_bounded C_summable
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr2 b) (by positivity)
  exact hs.tsum_le_tsum (fun b=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr2 b) (by positivity)) C_summable

private theorem bounded_local (G : PowerSeries ℤ) (t:ℝ) (q:ℕ) (hq:1<q)
    (hG:∀ m,|((G.coeff m:ℤ):ℝ)|≤((m:ℝ)+1)^2*(q:ℝ)^m)
    (hr:(q:ℝ)/(q:ℝ)^t≤1/2) :
    boundedSums t (ofPowerSeries q G) (1+C*((q:ℝ)/(q:ℝ)^t)) := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := (q:ℝ)/(q:ℝ)^t
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr1 : r<1 := by change r≤1/2 at hr; linarith
  have hcoeff (m:ℕ) : w (q^m)≤((m:ℝ)+1)^2*r^m := by
    simp only [w,weight,ofPowerSeries_apply_pow hq,Nat.cast_pow,r,div_pow]
    rw [←Real.rpow_natCast_mul (by positivity),mul_comm (m:ℝ) t,Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ (((m:ℝ)+1)^2*(q:ℝ)^m)/((q:ℝ)^t)^m :=
        div_le_div_of_nonneg_right (hG m) (by positivity)
      _ = _ := by ring
  have hoff (n:ℕ) (hn:n∉Set.range (q^·)) : w n=0 := by
    simp [w,weight,ofPowerSeries_apply hq,Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq
  have hsub : Function.support w ⊆ Set.range (q^·) := fun n hn=>by
    by_contra he
    exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q^·)) :=
    (majorant_summable r hr0 hr1).of_nonneg_of_le (fun _=>weight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc
    _ ≤ ∑' n,w n := hw.sum_le_tsum S (fun _ _=>weight_nonneg ..)
    _ = ∑' m:ℕ,w (q^m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m:ℕ,((m:ℝ)+1)^2*r^m := hcomp.tsum_le_tsum hcoeff (majorant_summable r hr0 hr1)
    _ ≤ _ := majorant_bound r hr0 hr

theorem polynomial_euler_summable {ι:Type*} (q:ι→ℕ) [Northcott q]
    (hq:∀ v,1<q v) (G:ι→PowerSeries ℤ) (h0:∀ v,(G v).constantCoeff=1)
    (hG:∀ v m,|(((G v).coeff m:ℤ):ℝ)|≤((m:ℝ)+1)^2*(q v:ℝ)^m)
    {s:ℂ} (hs:2<s.re) (hprime:Summable (fun v=>((q v:ℝ)^(s.re-1))⁻¹)) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v=>ofPowerSeries (q v) (G v))) s := by
  classical
  let u := fun v=>((q v:ℝ)^(s.re-1))⁻¹
  have hu (v:ι) : 0≤u v := by dsimp [u]; positivity
  have hratio (v:ι) : (q v:ℝ)/(q v:ℝ)^s.re=u v := by
    have hp : (0:ℝ)<q v := by exact_mod_cast (zero_lt_one.trans (hq v))
    unfold u
    rw [Real.rpow_sub hp,Real.rpow_one,inv_div]
  have hsmall (v:ι) : u v≤1/2 := by
    have hq2 : (2:ℝ)≤q v := by exact_mod_cast hq v
    have hp : (0:ℝ)<q v := by linarith
    have hh : (2:ℝ)≤(q v:ℝ)^(s.re-1) := by
      calc
        _ ≤ (q v:ℝ) := hq2
        _ = (q v:ℝ)^ (1:ℝ) := by rw [Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    unfold u
    rw [←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh
  have hbound (v:ι) : boundedSums s.re (ofPowerSeries (q v) (G v)) (1+C*u v) := by
    rw [←hratio]
    exact bounded_local _ _ _ (hq v) (hG v) (hratio v ▸ hsmall v)
  apply summable_of_boundedSums _ s (Real.exp (∑' v,C*u v))
  exact euler_bound_of_stable _ _ s.re _ (tendsTo_eulerProduct_ofPowerSeries q G h0)
    (fun v=>mul_nonneg C_nonneg (hu v)) (hprime.mul_left C) hbound

#print axioms polynomial_euler_summable
end FearlessPolynomialEuler
