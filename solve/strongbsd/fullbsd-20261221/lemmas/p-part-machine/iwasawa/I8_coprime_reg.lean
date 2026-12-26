import Mathlib

/-- Lemma 2b, regulator bullet: an index dividing d^r has no p-part when p does not divide d. -/
theorem padicValNat_eq_zero_of_dvd_pow {p d a r : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (ha : a ∣ d ^ r) : padicValNat p a = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hpa
  exact hpd (hp.dvd_of_dvd_pow (dvd_trans hpa ha))

/-- Lemma 2b, regulator bullet in full: from Reg(E) * [M : psihat M'] = Reg(E') * [M' : psi M]
(regulator_ratio) with both indices dividing d^r and p not dividing d,
v_p(Reg E) = v_p(Reg E') for rational regulators. -/
theorem padicValRat_reg_eq {p d r a b : ℕ} [hp : Fact p.Prime] (hpd : ¬ p ∣ d)
    (ha : a ∣ d ^ r) (hb : b ∣ d ^ r) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {R R' : ℚ} (hR : R ≠ 0) (hR' : R' ≠ 0) (h : R * (b : ℚ) = R' * (a : ℚ)) :
    padicValRat p R = padicValRat p R' := by
  have hva : padicValNat p a = 0 := padicValNat_eq_zero_of_dvd_pow hp.out hpd ha
  have hvb : padicValNat p b = 0 := padicValNat_eq_zero_of_dvd_pow hp.out hpd hb
  have e := congrArg (padicValRat p) h
  rw [padicValRat.mul hR (by exact_mod_cast hb0), padicValRat.mul hR' (by exact_mod_cast ha0),
    padicValRat.of_nat, padicValRat.of_nat, hva, hvb] at e
  simpa using e

#print axioms padicValNat_eq_zero_of_dvd_pow
#print axioms padicValRat_reg_eq
