import PrimeFormula
/-! Global Hasse bounds for the actual prime-power logarithmic coefficients. -/
namespace Campaign3Inverse
open NumberField IsDedekindDomain ArithmeticFunction Complex

theorem global_hasse (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    ‖(E.LFunction (p^k):ℂ)‖ ≤ (k+1:ℝ)*(Real.sqrt p)^k := by
  let v := FearlessGlobalRecurrence.place p hp
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
  have he : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ))
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  have h := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ)) k
  rw [qcard,he] at h
  rw [FearlessGlobalRecurrence.global_prime_power_eq E p k hp,Complex.norm_intCast]
  exact h

theorem quadratic_bound (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ‖(FearlessGlobalRecurrence.quadratic E p hp:ℂ)‖ ≤ (p:ℝ) := by
  classical
  let v := FearlessGlobalRecurrence.place p hp
  have he : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ))
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  unfold FearlessGlobalRecurrence.quadratic FearlessRecurrence.localQuadratic
  change ‖(((if _ then (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)):ℤ)
    else 0):ℤ):ℂ)‖ ≤ (p:ℝ)
  rw [qcard,he]
  split_ifs <;> simp

theorem norm_log_nat (p : ℕ) (hp : p.Prime) : ‖log (p:ℂ)‖ = Real.log p := by
  rw [← Complex.natCast_log, Complex.norm_real,Real.norm_of_nonneg]
  exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem mangoldt_hasse_prime (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ‖Mangoldt E p‖ ≤ 2 * Real.log p * Real.sqrt p := by
  rw [mangoldt_prime E p hp,norm_mul,norm_log_nat p hp]
  have h := global_hasse E p 1 hp
  have h' : ‖(E.LFunction p:ℂ)‖ ≤ 2 * Real.sqrt p := by simpa only [pow_one,Nat.cast_one,one_add_one_eq_two] using h
  calc
    _ ≤ Real.log p * (2 * Real.sqrt p) :=
      mul_le_mul_of_nonneg_left h' (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    _ = _ := by ring

theorem mangoldt_hasse_higher (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    ‖Mangoldt E (p^(k+2))‖ ≤ 2*(k+2:ℝ)*Real.log p*(Real.sqrt p)^(k+2) := by
  rw [mangoldt_prime_power E p k hp,norm_mul,norm_log_nat p hp]
  have h0 := global_hasse E p k hp
  have h2 := global_hasse E p (k+2) hp
  have hb := quadratic_bound E p hp
  have hsq : (Real.sqrt p)^2 = (p:ℝ) := Real.sq_sqrt (by positivity)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    _ ≤ Real.log p * (‖(E.LFunction (p^(k+2)):ℂ)‖ +
      ‖(FearlessGlobalRecurrence.quadratic E p hp:ℂ)*(E.LFunction (p^k):ℂ)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hlog
    _ ≤ Real.log p * ((k+2+1:ℝ)*(Real.sqrt p)^(k+2) +
      (p:ℝ)*((k+1:ℝ)*(Real.sqrt p)^k)) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ hlog
      apply add_le_add
      · exact_mod_cast h2
      · exact mul_le_mul hb h0 (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add,hsq]; ring

#print axioms global_hasse
#print axioms quadratic_bound
#print axioms norm_log_nat
#print axioms mangoldt_hasse_prime
#print axioms mangoldt_hasse_higher
end Campaign3Inverse
