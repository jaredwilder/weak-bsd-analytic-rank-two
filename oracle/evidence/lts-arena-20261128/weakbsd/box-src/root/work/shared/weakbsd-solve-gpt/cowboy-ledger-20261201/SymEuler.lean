import SymSquare
/-! Global Dirichlet-convolution identity for the square of elliptic coefficients,
including all bad-prime factors, with a genuine symmetric-square Euler product. -/
namespace CowboySymSquare
open Campaign3Inverse FearlessGlobalRecurrence ArithmeticFunction PowerSeries
open scoped Classical
noncomputable def squareSeries (E : WeierstrassCurve ℚ) (p : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => E.LFunction (p^k)^2)
noncomputable def den (a b : ℤ) : PowerSeries ℤ :=
  1 - C (a^2-b)*X + C (b*(a^2-b))*X^2 - C (b^3)*X^3
noncomputable def num (b : ℤ) : PowerSeries ℤ := 1 + C b * X

theorem squareSeries_const (E : WeierstrassCurve ℚ) (p : ℕ) :
    (squareSeries E p).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [squareSeries,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one]

theorem den_const (a b : ℤ) : (den a b).constantCoeff = 1 := by simp [den]
theorem num_const (b : ℤ) : (num b).constantCoeff = 1 := by simp [num]

theorem shifted_coeff (S : PowerSeries ℤ) (a : ℤ) (k n : ℕ) :
    coeff n ((C a * X^k)*S) = if k ≤ n then a * coeff (n-k) S else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

theorem local_square_den (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    den (E.LFunction p) (quadratic E p hp) * squareSeries E p =
    num (quadratic E p hp) := by
  apply PowerSeries.ext
  intro n
  let a := E.LFunction p
  let b := quadratic E p hp
  change coeff n (den a b * squareSeries E p) = coeff n (num b)
  unfold den num
  rw [sub_mul,add_mul,sub_mul,one_mul]
  rw [map_sub (coeff n),map_add (coeff n),map_sub (coeff n),map_add (coeff n)]
  have hs (c : ℤ) : coeff n (C c * X * squareSeries E p) =
      if 1 ≤ n then c * coeff (n-1) (squareSeries E p) else 0 := by
    simpa only [pow_one] using shifted_coeff (squareSeries E p) c 1 n
  have hn : coeff n (C b * X : PowerSeries ℤ) = if n=1 then b else 0 := by
    simpa only [pow_one] using coeff_C_mul_X_pow b 1 n
  rw [hs,shifted_coeff,shifted_coeff,hn]
  simp only [squareSeries,coeff_mk,coeff_one]
  have h1 : E.LFunction (p^0) = 1 := by
    rw [pow_zero,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one]
  have h2 : E.LFunction (p^2) = a^2-b := by
    have h := global_recurrence E p 0 hp
    rw [show 0+2=2 by decide,show 0+1=1 by decide,pow_one,h1,mul_one] at h
    simpa [a,b,pow_two] using h
  rcases n with _ | _ | _ | n
  · simp [(GPT62RationalEulerMult.elliptic_euler_mult E).map_one]
  · simp [(GPT62RationalEulerMult.elliptic_euler_mult E).map_one,a]
  · simp [(GPT62RationalEulerMult.elliptic_euler_mult E).map_one,h2,a,b,pow_one] <;> ring
  · have h := elliptic_square_recurrence E p n hp
    simp only [if_neg (show n+1+1+1 ≠ 0 by omega),
      if_neg (show n+1+1+1 ≠ 1 by omega),
      if_pos (show 1 ≤ n+1+1+1 by omega),
      if_pos (show 2 ≤ n+1+1+1 by omega),
      if_pos (show 3 ≤ n+1+1+1 by omega),zero_add]
    rw [show n+1+1+1=n+3 by omega,
      show n+3-1=n+2 by omega,show n+3-2=n+1 by omega,
      show n+3-3=n by omega,h]
    change (a^2-b)*E.LFunction (p^(n+2))^2 -
      b*(a^2-b)*E.LFunction (p^(n+1))^2+b^3*E.LFunction (p^n)^2 -
      (a^2-b)*E.LFunction (p^(n+2))^2 +
      b*(a^2-b)*E.LFunction (p^(n+1))^2 -
      b^3*E.LFunction (p^n)^2 = 0
    ring

noncomputable def symSeries (a b : ℤ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (den a b) 1
theorem symSeries_const (a b : ℤ) : (symSeries a b).constantCoeff = 1 := by simp [symSeries]
theorem symSeries_inverse (a b : ℤ) : den a b * symSeries a b = 1 :=
  PowerSeries.mul_invOfUnit _ _ (den_const a b)

theorem local_rankin_selberg (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    squareSeries E p = num (quadratic E p hp) *
      symSeries (E.LFunction p) (quadratic E p hp) := by
  let a := E.LFunction p
  let b := quadratic E p hp
  calc
    _ = (symSeries a b * den a b) * squareSeries E p := by
      rw [mul_comm (symSeries a b),symSeries_inverse,one_mul]
    _ = _ := by rw [mul_assoc,local_square_den E p hp]; exact mul_comm _ _

noncomputable def Sym (E : WeierstrassCurve ℚ) : ArithmeticFunction ℤ :=
  eulerProduct (fun v : Place => ofPowerSeries (q v)
    (symSeries (E.LFunction (q v)) (quadratic E (q v) (qprime v))))
noncomputable def Numer (E : WeierstrassCurve ℚ) : ArithmeticFunction ℤ :=
  eulerProduct (fun v : Place => ofPowerSeries (q v) (num (quadratic E (q v) (qprime v))))

theorem Sym_mult (E : WeierstrassCurve ℚ) : (Sym E).IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact ⟨q v,1,(Nat.prime_iff).mp (qprime v),by decide,by simp⟩
  · exact symSeries_const _ _
theorem Numer_mult (E : WeierstrassCurve ℚ) : (Numer E).IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact ⟨q v,1,(Nat.prime_iff).mp (qprime v),by decide,by simp⟩
  · exact num_const _

theorem Sym_ppow (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) :
    Sym E ((q v)^k) = (symSeries (E.LFunction (q v)) (quadratic E (q v) (qprime v))).coeff k :=
  FearlessEuler.euler_at_prime q _ qprime qinjective (fun _ => symSeries_const _ _) v k
theorem Numer_ppow (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) :
    Numer E ((q v)^k) = (num (quadratic E (q v) (qprime v))).coeff k :=
  FearlessEuler.euler_at_prime q _ qprime qinjective (fun _ => num_const _) v k

/-- Global pointwise-square Dirichlet coefficients = numerator Euler product * symmetric-square coefficients.
All local Euler factors, including bad reduction, are explicitly included. -/
theorem global_rankin_selberg (E : WeierstrassCurve ℚ) :
    E.LFunction.pmul E.LFunction = Numer E * Sym E := by
  have he := GPT62RationalEulerMult.elliptic_euler_mult E
  apply ((he.pmul he).eq_iff_eq_on_prime_powers _ _ ((Numer_mult E).mul (Sym_mult E))).mpr
  intro p k hp
  let v : Place := place p hp
  have hv : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ))
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  rw [← hv]
  calc
    _ = (ofPowerSeries (q v) (squareSeries E (q v))) ((q v)^k) := by
      rw [ofPowerSeries_apply_pow (qprime v).one_lt]
      simp [squareSeries,pmul_apply,pow_two]
    _ = (ofPowerSeries (q v) (num (quadratic E (q v) (qprime v))) *
        ofPowerSeries (q v) (symSeries (E.LFunction (q v)) (quadratic E (q v) (qprime v)))) ((q v)^k) := by
      rw [← map_mul,← local_rankin_selberg E (q v) (qprime v)]
    _ = _ := by
      apply FearlessEuler.mul_restriction (q v) (qprime v)
      · intro j; rw [Numer_ppow,ofPowerSeries_apply_pow (qprime v).one_lt]
      · intro j; rw [Sym_ppow,ofPowerSeries_apply_pow (qprime v).one_lt]

#print axioms local_square_den
#print axioms local_rankin_selberg
#print axioms Sym_mult
#print axioms Numer_mult
#print axioms Sym_ppow
#print axioms Numer_ppow
#print axioms global_rankin_selberg
end CowboySymSquare
