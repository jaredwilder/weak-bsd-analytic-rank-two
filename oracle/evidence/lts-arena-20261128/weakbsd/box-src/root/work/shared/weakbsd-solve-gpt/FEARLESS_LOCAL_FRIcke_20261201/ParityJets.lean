import LocalFricke
/-! Remove half of the local Taylor constraints exactly, and show that the
true parity and scale are singled out by this infinite sequence of tests. -/
namespace FearlessLocalFricke
open FearlessUniversalFricke FearlessUniversalMomentBound FearlessSignVariation
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

theorem defect_jet (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c) (j:ℕ) :
    iteratedDeriv j (defect E c e) 0 =
      ((-1:ℝ)^j-e)*iteratedDeriv j (G E c) 0 := by
  have hn : AnalyticAt ℝ (fun x:ℝ=> -x) 0 := by fun_prop
  have h := (G_analytic E c hc (-(0:ℝ))).comp hn
  have hg := G_analytic E c hc 0
  unfold defect
  have h1 : ContDiffAt ℝ j (fun u:ℝ=>G E c (-u)) 0 := h.contDiffAt
  have h2 : ContDiffAt ℝ j (fun u:ℝ=>e*G E c u) 0 := ((analyticAt_const (v:=e)).mul hg).contDiffAt
  rw [iteratedDeriv_fun_sub h1 h2]
  rw [iteratedDeriv_comp_neg, iteratedDeriv_const_mul_field]
  · simp only [neg_zero,smul_eq_mul]
    ring

theorem parity_jet_iff_fricke (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c) :
    FrickeLaw E c (e:ℂ) ↔
      ∀ j:ℕ, e≠(-1:ℝ)^j → iteratedDeriv j (G E c) 0=0 := by
  rw [fricke_iff_all_defect_jets E c e hc]
  constructor
  · intro h j hj
    have hh := h j
    rw [defect_jet E c e hc j] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hj.symm)
  · intro h j
    rw [defect_jet E c e hc j]
    by_cases hj:e=(-1:ℝ)^j
    · simp [hj]
    · rw [h j hj,mul_zero]

theorem finite_parity_failure (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c)
    (h:¬FrickeLaw E c (e:ℂ)) :
    ∃ j:ℕ,e≠(-1:ℝ)^j ∧ iteratedDeriv j (G E c) 0≠0 := by
  by_contra! hh
  exact h ((parity_jet_iff_fricke E c e hc).mpr hh)

theorem E29_even_jets_zero (j:ℕ) (hj:Even j) :
    iteratedDeriv j (G (FearlessPrimeFamily.W 29) FearlessExplicit29.C) 0=0 := by
  apply (parity_jet_iff_fricke _ _ (-1) FearlessExplicit29.Cpos).mp
    (by simpa using FearlessExplicit29.fricke) j
  rw [hj.neg_one_pow]
  norm_num

theorem E29_wrong_sign_finite_failure :
    ∃ j:ℕ, Odd j ∧ iteratedDeriv j
      (G (FearlessPrimeFamily.W 29) FearlessExplicit29.C) 0≠0 := by
  obtain ⟨j,hj,hne⟩ := finite_parity_failure _ _ 1 FearlessExplicit29.Cpos
    (by simpa using FearlessFrickeRigidity.E29_no_wrong_sign)
  refine ⟨j,?_,hne⟩
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_one_pow] at hj
    exact False.elim (hj rfl)
  · exact ho

theorem E29_wrong_scale_finite_failure (d:ℝ) (hd:0<d)
    (hne:d≠FearlessExplicit29.C) (e:ℝ) :
    ∃ j:ℕ,e≠(-1:ℝ)^j ∧ iteratedDeriv j
      (G (FearlessPrimeFamily.W 29) d) 0≠0 :=
  finite_parity_failure _ d e hd (FearlessFrickeRigidity.E29_no_wrong_scale d hd (e:ℂ) hne)

#print axioms defect_jet
#print axioms parity_jet_iff_fricke
#print axioms finite_parity_failure
#print axioms E29_even_jets_zero
#print axioms E29_wrong_sign_finite_failure
#print axioms E29_wrong_scale_finite_failure
end FearlessLocalFricke
