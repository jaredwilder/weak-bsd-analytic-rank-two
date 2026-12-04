import PrimeSupport
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial ArithmeticFunction NumberField Filter
noncomputable section
set_option maxHeartbeats 6000000

theorem mul_prime_congr {f g f' g':ArithmeticFunction ℤ} {p:ℕ} (hp:p.Prime)
    (hf:∀ k:ℕ,f (p^k)=f' (p^k)) (hg:∀ k:ℕ,g (p^k)=g' (p^k)) (k:ℕ) :
    (f*g) (p^k)=(f'*g') (p^k) := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx |> Nat.dvd_of_mem_divisors)
  obtain ⟨j,hj,hE⟩ := (Nat.dvd_prime_pow hp).mp (Nat.snd_mem_divisors_of_mem_antidiagonal hx |> Nat.dvd_of_mem_divisors)
  rw [he,hE,hf,hg]

theorem prod_prime_one {ι:Type*} (f:ι→ArithmeticFunction ℤ) (t:Finset ι) {p:ℕ} (hp:p.Prime)
    (ht:∀ i∈t,∀ k:ℕ,f i (p^k)=(1:ArithmeticFunction ℤ) (p^k)) :
    ∀ k:ℕ,(∏ i∈t,f i) (p^k)=(1:ArithmeticFunction ℤ) (p^k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    intro k
    rw [Finset.prod_insert hi,←one_mul (1:ArithmeticFunction ℤ)]
    exact mul_prime_congr hp (ht i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>ht j (Finset.mem_insert_of_mem hj))) k

theorem euler_prime_finite {ι:Type*} (f:ι→ArithmeticFunction ℤ) (t:Finset ι)
    (hf:∀ n,∀ᶠ i in cofinite,f i n=(1:ArithmeticFunction ℤ) n)
    {p:ℕ} (hp:p.Prime) (ht:∀ i∉t,∀ k:ℕ,f i (p^k)=(1:ArithmeticFunction ℤ) (p^k)) (k:ℕ) :
    eulerProduct f (p^k)=(∏ i∈t,f i) (p^k) := by
  classical
  have he:=tendsTo_eulerProduct_of_tendsTo f hf (p^k)
  have he' : ∀ᶠ s:Finset ι in atTop,t⊆s := eventually_ge_atTop t
  have hh : ∀ᶠ s:Finset ι in atTop,(∏ i∈s,f i) (p^k)=(∏ i∈t,f i) (p^k) := he'.mono (fun s hs=>by
    calc
      _ = ((∏ i∈s\t,f i)*(∏ i∈t,f i)) (p^k) := by rw [Finset.prod_sdiff hs]
      _ = ((1:ArithmeticFunction ℤ)*(∏ i∈t,f i)) (p^k) := mul_prime_congr hp
        (prod_prime_one f (s\t) hp (fun i hi=>ht i (Finset.mem_sdiff.mp hi).2)) (fun j=>rfl) k
      _ = _ := by rw [one_mul])
  have hfinal : ∀ᶠ s:Finset ι in atTop,eulerProduct f (p^k)=(∏ i∈t,f i) (p^k) := by
    filter_upwards [he,hh] with s h1 h2
    exact h1.symm.trans h2
  exact Filter.eventually_const.mp hfinal

variable {K:Type*} [Field K] [NumberField K]
variable (W:WeierstrassCurve K)

def localP (V:HeightOneSpectrum (RingOfIntegers K)) : Polynomial ℤ :=
  (W.baseChange (BSDLift.Fv V)).localPolynomial (BSDLift.Rv V)

def localF (V:HeightOneSpectrum (RingOfIntegers K)) : ArithmeticFunction ℤ :=
  (W.baseChange (BSDLift.Fv V)).localEulerFactor (BSDLift.Rv V)

theorem localF_eq (V:HeightOneSpectrum (RingOfIntegers K)) :
    localF W V=fac (nq V) (localP W V) := rfl

theorem localF_mult (V:HeightOneSpectrum (RingOfIntegers K)) : (localF W V).IsMultiplicative := by
  rw [localF_eq]
  unfold fac
  apply isMultiplicative_ofPowerSeries_of_isPrimePow _ (nq_prime_pow V)
  simp [PowerSeries.constantCoeff_invOfUnit]

theorem LFunction_mult : W.LFunction.IsMultiplicative :=
  isMultiplicative_eulerProduct (localF W) (localF_mult W)

theorem localF_cofinite (n:ℕ) :
    ∀ᶠ V in cofinite,localF W V n=(1:ArithmeticFunction ℤ) n := by
  apply WeierstrassCurve.cofinite_trivial_of_card_tendsto
    (fun V:HeightOneSpectrum (RingOfIntegers K)=>BSDLift.Rv V)
    (fun V=>BSDLift.Fv V) (fun V=>W.baseChange (BSDLift.Fv V)) (nq_gt)
  intro m
  have hf:=Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R:=RingOfIntegers K) m
  exact hf.subset (fun V h=>by change nq V ≤ m at h; change Ideal.absNorm V.asIdeal ≤ m; simpa only [nq_norm] using h)

theorem localF_outside (V:HeightOneSpectrum (RingOfIntegers K)) (p:ℕ) (hp:p.Prime)
    (hV:(p:RingOfIntegers K)∉V.asIdeal) (k:ℕ) :
    localF W V (p^k)=(1:ArithmeticFunction ℤ) (p^k) := by
  by_cases hk:k=0
  · subst k
    rw [pow_zero]
    exact (WeierstrassCurve.localEulerFactor_apply_one _ _).trans (by simp)
  have hp1:p^k≠1 := (one_lt_pow' hp.one_lt hk).ne'
  rw [ArithmeticFunction.one_apply_ne hp1]
  apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (nq_gt V)
  rintro ⟨i,hi⟩
  change nq V^i=p^k at hi
  have hi0:i≠0 := by intro h; rw [h,pow_zero] at hi; exact hp1 hi.symm
  obtain ⟨q,hq,hqm⟩:=prime_under V
  obtain ⟨j,hj,hEq⟩:=norm_prime_support V q hq hqm
  rw [hEq,←pow_mul] at hi
  have hdvd : q∣p^k := hi ▸ dvd_pow_self q (Nat.mul_ne_zero hj.ne' hi0)
  have he: q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  exact hV (he ▸ hqm)

theorem LFunction_prime_fibre (p:ℕ) (hp:p.Prime) (t:Finset (HeightOneSpectrum (RingOfIntegers K)))
    (ht:∀ V,(p:RingOfIntegers K)∈V.asIdeal → V∈t) (k:ℕ) :
    W.LFunction (p^k)=(∏ V∈t,localF W V) (p^k) := by
  exact euler_prime_finite (localF W) t (localF_cofinite W) hp
    (fun V hV=>localF_outside W V p hp (fun h=>hV (ht V h))) k

#print axioms euler_prime_finite
#print axioms LFunction_mult
#print axioms LFunction_prime_fibre
end
end BSDExcept
