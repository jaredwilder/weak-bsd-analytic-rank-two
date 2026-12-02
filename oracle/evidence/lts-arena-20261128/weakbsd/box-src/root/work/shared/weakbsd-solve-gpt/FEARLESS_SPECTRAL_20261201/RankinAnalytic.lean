import PolynomialEuler
/-! Genuine analytic Rankin-Selberg convolution on Re(s)>2.
No pole, nonvanishing at the boundary, or rank correspondence assumed. -/
namespace FearlessSymAnalytic
open Complex PowerSeries CowboySymSquare Campaign3Inverse FearlessGlobalRecurrence ArithmeticFunction
open NumberField IsDedekindDomain
set_option maxHeartbeats 10000000

theorem q_norm (v:Place) : q v=v.asIdeal.absNorm :=
  (qcard v).symm.trans (BSDResearch.local_card_eq_norm v)

theorem euler_summable (G:Place→PowerSeries ℤ) (h0:∀ v,(G v).constantCoeff=1)
    (hG:∀ v k,|(((G v).coeff k:ℤ):ℝ)|≤((k:ℝ)+1)^2*(q v:ℝ)^k)
    (s:ℂ) (hs:2<s.re) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v=>ofPowerSeries (q v) (G v))) s := by
  letI : Northcott q := by
    have hh : q=fun v:Place=>Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := funext fun v=>(qcard v).symm
    rw [hh]
    exact BSDResearch.local_card_northcott
  apply FearlessPolynomialEuler.polynomial_euler_summable q (fun v=>(qprime v).one_lt) G h0 hG hs
  simpa only [q_norm] using (BSDResearch.prime_norm_summable (K:=ℚ) (s.re-1) (by linarith))

theorem Sym_summable (E:WeierstrassCurve ℚ) (s:ℂ) (hs:2<s.re) :
    LSeriesSummable (fun n:ℕ=>(CowboySymSquare.Sym E n:ℂ)) s := by
  unfold CowboySymSquare.Sym
  exact euler_summable _ (fun v=>symSeries_const _ _)
    (fun v k=>sym_local_bound E (q v) k (qprime v)) s hs

theorem num_coeff_bound (b:ℤ) (p:ℕ) (hb:|(b:ℝ)|≤p) (k:ℕ) :
    |((num b).coeff k:ℝ)|≤((k:ℝ)+1)^2*(p:ℝ)^k := by
  rcases k with _ | _ | k
  · simp [num]
  · simp [num,PowerSeries.coeff_one,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_C]
    linarith
  · have hh := PowerSeries.coeff_C_mul_X_pow b 1 (k+1+1)
    rw [pow_one] at hh
    unfold num
    rw [map_add,hh]
    simp [PowerSeries.coeff_one]
    positivity

theorem Numer_summable (E:WeierstrassCurve ℚ) (s:ℂ) (hs:2<s.re) :
    LSeriesSummable (fun n:ℕ=>(Numer E n:ℂ)) s := by
  unfold Numer
  apply euler_summable _ (fun v=>num_const _) _ s hs
  intro v k
  apply num_coeff_bound
  simpa [Complex.norm_intCast] using quadratic_bound E (q v) (qprime v)

theorem square_summable (E:WeierstrassCurve ℚ) (s:ℂ) (hs:2<s.re) :
    LSeriesSummable (fun n:ℕ=>(E.LFunction n:ℂ)^2) s := by
  have he : (fun n:ℕ=>(E.LFunction n:ℂ)^2) =
      (↑((Numer E:ArithmeticFunction ℂ)*(CowboySymSquare.Sym E:ArithmeticFunction ℂ)):ℕ→ℂ) := by
    funext n
    rw [←ArithmeticFunction.intCoe_mul,←global_rankin_selberg]
    simp [ArithmeticFunction.pmul_apply,pow_two]
  rw [he]
  exact LSeriesSummable_mul (Numer_summable E s hs) (Sym_summable E s hs)

theorem analytic_rankin_selberg (E:WeierstrassCurve ℚ) (s:ℂ) (hs:2<s.re) :
    LSeries (fun n:ℕ=>(E.LFunction n:ℂ)^2) s =
      LSeries (fun n:ℕ=>(Numer E n:ℂ)) s * LSeries (fun n:ℕ=>(CowboySymSquare.Sym E n:ℂ)) s := by
  have he : (fun n:ℕ=>(E.LFunction n:ℂ)^2) =
      (↑((Numer E:ArithmeticFunction ℂ)*(CowboySymSquare.Sym E:ArithmeticFunction ℂ)):ℕ→ℂ) := by
    funext n
    rw [←ArithmeticFunction.intCoe_mul,←global_rankin_selberg]
    simp [ArithmeticFunction.pmul_apply,pow_two]
  rw [he]
  exact LSeries_mul' (Numer_summable E s hs) (Sym_summable E s hs)

#print axioms Sym_summable
#print axioms Numer_summable
#print axioms square_summable
#print axioms analytic_rankin_selberg
end FearlessSymAnalytic
