import Mathlib
/-! Uniqueness of analytic solutions of the elliptic differential system
by an exact Taylor-jet induction, no real or complex ODE library premise. -/
namespace GPT62Night
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

theorem linear_second_order_unique {f a : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (ha : AnalyticAt ℂ a z)
    (h0 : f z = 0) (h1 : deriv f z = 0)
    (hode : deriv (deriv f) =ᶠ[𝓝 z] a * f) :
    f =ᶠ[𝓝 z] 0 := by
  have hz : ∀ n : ℕ, iteratedDeriv n f z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · simpa using h0
      · simpa [iteratedDeriv_succ] using h1
      · rw [iteratedDeriv_succ',iteratedDeriv_succ',
          (hode.iteratedDeriv n).eq_of_nhds,
          iteratedDeriv_mul ha.contDiffAt hf.contDiffAt]
        apply Finset.sum_eq_zero
        intro i hi
        rw [ih (n-i) (by omega),mul_zero]
  have ho : analyticOrderAt f z = ⊤ := by
    by_contra ht
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
    have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hn.symm
    exact h.2 (hz n)
  exact analyticOrderAt_eq_top.mp ho

theorem elliptic_second_order_unique {f g : ℂ → ℂ} {z c : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (h0 : f z = g z) (h1 : deriv f z = deriv g z)
    (hF : deriv (deriv f) =ᶠ[𝓝 z] fun t => 6*(f t)^2-c)
    (hG : deriv (deriv g) =ᶠ[𝓝 z] fun t => 6*(g t)^2-c) :
    f =ᶠ[𝓝 z] g := by
  have hD : deriv (f-g) =ᶠ[𝓝 z] deriv f-deriv g := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht hu
    exact deriv_sub ht.differentiableAt hu.differentiableAt
  have hDD : deriv (deriv (f-g)) =ᶠ[𝓝 z] (fun t => 6*(f t+g t))*(f-g) := by
    filter_upwards [hD.deriv,hf.deriv.eventually_analyticAt,hg.deriv.eventually_analyticAt,hF,hG] with t h ht hu hft hgt
    rw [h,deriv_sub ht.differentiableAt hu.differentiableAt]
    change deriv (deriv f) t - deriv (deriv g) t = 6*(f t+g t)*(f t-g t)
    rw [hft,hgt]
    ring
  have h := linear_second_order_unique (hf.sub hg) (show AnalyticAt ℂ (fun t => 6*(f t+g t)) z by fun_prop)
    (sub_eq_zero.mpr h0) (by rw [hD.eq_of_nhds]; exact sub_eq_zero.mpr h1) hDD
  filter_upwards [h] with t ht
  exact sub_eq_zero.mp ht

theorem analytic_punctured_eq {f g : ℂ→ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f =ᶠ[𝓝 z] g := by
  have hD := (hf.sub hg).eventually_eq_zero_or_eventually_ne_zero
  rcases hD with hD|hD
  · filter_upwards [hD] with t ht
    exact sub_eq_zero.mp ht
  · have hh : ∀ᶠ t in 𝓝[≠] z, False := by
      filter_upwards [h,hD] with t he hn
      exact hn (sub_eq_zero.mpr he)
    obtain ⟨_, hf⟩ := hh.exists
    exact hf.elim

#print axioms linear_second_order_unique
#print axioms elliptic_second_order_unique
#print axioms analytic_punctured_eq
end GPT62Night
