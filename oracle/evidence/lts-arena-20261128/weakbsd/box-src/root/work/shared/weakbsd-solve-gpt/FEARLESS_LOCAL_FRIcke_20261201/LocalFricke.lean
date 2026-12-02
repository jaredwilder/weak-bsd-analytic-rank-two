import UniqueFrickeControl
import K5000FirstMomentOnly
import E2605SingleRealMomentWall
import SharpHeat2
/-! An exact local Taylor criterion for the actual universal Fricke identity.
The criterion is equivalent, not a proof of universal existence. -/
namespace FearlessLocalFricke
open FearlessUniversalFricke FearlessUniversalMomentBound FearlessSignVariation
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def G (E:WeierstrassCurve ℚ) (c u:ℝ) : ℝ :=
  Real.exp u * F E c (Real.exp u)

noncomputable def defect (E:WeierstrassCurve ℚ) (c e u:ℝ) : ℝ :=
  G E c (-u)-e*G E c u

theorem G_analytic (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (u:ℝ) :
    AnalyticAt ℝ (G E c) u := by
  have he : AnalyticAt ℝ Real.exp u := by fun_prop
  have h := (heat_real_analytic E c hc (Real.exp u) (Real.exp_pos _)).comp he
  exact he.mul h

theorem defect_analytic (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c) (u:ℝ) :
    AnalyticAt ℝ (defect E c e) u := by
  have hn : AnalyticAt ℝ (fun x:ℝ=> -x) u := by fun_prop
  have h := (G_analytic E c hc (-u)).comp hn
  exact h.sub ((analyticAt_const (v:=e)).mul (G_analytic E c hc u))

theorem global_of_local (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c)
    (h:∀ᶠ u in 𝓝 (0:ℝ), defect E c e u=0) :
    ∀ u, defect E c e u=0 := by
  have ha : AnalyticOnNhd ℝ (defect E c e) univ :=
    fun u _=>defect_analytic E c e hc u
  have h0 : AnalyticOnNhd ℝ (0:ℝ→ℝ) univ := fun u _=>analyticAt_const
  have hh : defect E c e =ᶠ[𝓝 (0:ℝ)] 0 := h
  have heq := ha.eq_of_eventuallyEq h0 hh
  intro u
  rw [heq]
  rfl

theorem zero_jets_local (f:ℝ→ℝ) (h:AnalyticAt ℝ f 0)
    (hz:∀ j:ℕ, iteratedDeriv j f 0=0) :
    ∀ᶠ u in 𝓝 (0:ℝ), f u=0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨n,hn'⟩ := WithTop.ne_top_iff_exists.mp hn
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h).mp hn'.symm
  exact hh.2 (hz n)

theorem real_heat_cast (E:WeierstrassCurve ℚ) (c t:ℝ) :
    (F E c t:ℂ)=heat E c t := by
  have hh := GPT6UniversalHeatTail.real_elliptic_heat_eq_complex_actual E c t
  have hr := congrArg Complex.re hh
  change _ = F E c t at hr
  rw [Complex.ofReal_re] at hr
  rw [←hr]
  exact hh

theorem fricke_of_defect_zero (E:WeierstrassCurve ℚ) (c e:ℝ)
    (h:∀ u,defect E c e u=0) : FrickeLaw E c (e:ℂ) := by
  intro t ht
  have hh := h (Real.log t)
  unfold defect G at hh
  rw [Real.exp_neg,Real.exp_log ht] at hh
  have heq : F E c (1/t)=e*t^2*F E c t := by
    have hh' : t⁻¹*F E c t⁻¹=e*(t*F E c t) := sub_eq_zero.mp hh
    field_simp [ht.ne'] at hh'
    rw [one_div] at hh' ⊢
    linear_combination hh'
  rw [←real_heat_cast E c (1/t),←real_heat_cast E c t,heq]
  push_cast
  ring

theorem defect_zero_of_fricke (E:WeierstrassCurve ℚ) (c e:ℝ)
    (h:FrickeLaw E c (e:ℂ)) : ∀ u,defect E c e u=0 := by
  intro u
  have hh := h (Real.exp u) (Real.exp_pos _)
  rw [←real_heat_cast E c (1/Real.exp u),←real_heat_cast E c (Real.exp u)] at hh
  have heq : F E c (1/Real.exp u)=e*(Real.exp u)^2*F E c (Real.exp u) := by
    exact_mod_cast hh
  unfold defect G
  rw [Real.exp_neg,←one_div,heq]
  field_simp <;> ring

theorem fricke_iff_all_defect_jets (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c) :
    FrickeLaw E c (e:ℂ) ↔ ∀ j:ℕ, iteratedDeriv j (defect E c e) 0=0 := by
  constructor
  · intro h j
    have he : defect E c e=0 := funext (defect_zero_of_fricke E c e h)
    rw [he]
    simp
  · intro h
    exact fricke_of_defect_zero E c e (global_of_local E c e hc
      (zero_jets_local _ (defect_analytic E c e hc 0) h))

theorem finite_failure (E:WeierstrassCurve ℚ) (c e:ℝ) (hc:0<c)
    (h:¬FrickeLaw E c (e:ℂ)) :
    ∃ j:ℕ,iteratedDeriv j (defect E c e) 0≠0 := by
  by_contra! hn
  exact h ((fricke_iff_all_defect_jets E c e hc).mpr hn)

#print axioms G_analytic
#print axioms defect_analytic
#print axioms global_of_local
#print axioms zero_jets_local
#print axioms real_heat_cast
#print axioms fricke_of_defect_zero
#print axioms defect_zero_of_fricke
#print axioms fricke_iff_all_defect_jets
#print axioms finite_failure
end FearlessLocalFricke
