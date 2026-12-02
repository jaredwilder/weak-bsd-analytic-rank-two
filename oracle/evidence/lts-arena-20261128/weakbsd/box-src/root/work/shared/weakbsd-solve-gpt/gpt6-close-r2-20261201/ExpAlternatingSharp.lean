import ExpCertificateCore
import Mathlib
/-!
SOLVE campaign: precise ONE-SIDED exponential enclosures from Leibniz's
alternating-series theorem, instead of an unnecessarily symmetric 1e-37
Taylor error. Needed to verify the original 10^35-precision E2605
exponential witnesses without weakening their tight lower endpoints.
The 34-term negative exponential Taylor polynomial is ALWAYS a
lower bound and the 33-term polynomial an upper bound for 0≤x≤1.
-/
namespace GPT6WitnessBridge
open Real Finset Filter
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def expTaylor33 (y:ℝ) : ℝ :=
  ∑ i ∈ Finset.range 33, y^i/(i.factorial:ℝ)

private theorem exp_magnitude_antitone (x : ℝ)
    (hx0:0≤x) (hx1:x≤1) :
    Antitone (fun n : ℕ => x^n/(n.factorial:ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hfac : (0:ℝ)<(n.factorial:ℝ) := by positivity
  have hnp : (0:ℝ)<(n+1:ℝ) := by positivity
  have hratio : x/(n+1:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnp).mpr
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith
  have hEq :
      x^(n+1)/((n+1).factorial:ℝ) =
        (x^n/(n.factorial:ℝ))*(x/(n+1:ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [ne_of_gt hfac, ne_of_gt hnp]
  change x^(n+1)/((n+1).factorial:ℝ) ≤ x^n/(n.factorial:ℝ)
  rw [hEq]
  calc
    (x^n/(n.factorial:ℝ))*(x/(n+1:ℝ)) ≤
       (x^n/(n.factorial:ℝ))*1 :=
       mul_le_mul_of_nonneg_left hratio
         (div_nonneg (pow_nonneg hx0 _) hfac.le)
    _ = x^n/(n.factorial:ℝ) := by ring

/-- Sharp one-sided alternating Taylor sandwich, with no numerical
roundoff whatsoever, valid at every rational subunit exponent. -/
theorem exp_neg_alternating33_34_sharp
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    GPT6Strike.expTaylor34 (-x) ≤ Real.exp (-x) ∧
       Real.exp (-x) ≤ expTaylor33 (-x) := by
  let f : ℕ → ℝ := fun n => x^n/(n.factorial:ℝ)
  have hf : Antitone f := exp_magnitude_antitone x hx0 hx1
  have hs : Summable f := Real.summable_pow_div_factorial x
  have heq : (∑' i : ℕ, (-1:ℝ)^i*f i) = Real.exp (-x) := by
    calc
      _ = ∑'i:ℕ, (-x)^i/(i.factorial:ℝ) := by
        apply tsum_congr
        intro i
        change (-1:ℝ)^i * (x^i/(i.factorial:ℝ)) =
          (-x)^i/(i.factorial:ℝ)
        rw [neg_pow]
        ring
      _ = Real.exp (-x) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hT := hs.tendsto_alternating_series_tsum
  rw [heq] at hT
  have hlo := hf.alternating_series_le_tendsto hT 17
  have hhi := hf.tendsto_le_alternating_series hT 16
  have h34 : (∑ i ∈ Finset.range 34, (-1:ℝ)^i*f i) =
      GPT6Strike.expTaylor34 (-x) := by
    unfold GPT6Strike.expTaylor34
    apply sum_congr rfl
    intro i hi
    change (-1:ℝ)^i * (x^i/(i.factorial:ℝ)) =
       (-x)^i/(i.factorial:ℝ)
    rw [neg_pow]
    ring
  have h33 : (∑ i ∈ Finset.range 33, (-1:ℝ)^i*f i) =
      expTaylor33 (-x) := by
    unfold expTaylor33
    apply sum_congr rfl
    intro i hi
    change (-1:ℝ)^i * (x^i/(i.factorial:ℝ)) =
       (-x)^i/(i.factorial:ℝ)
    rw [neg_pow]
    ring
  constructor
  · rw [←h34]
    exact hlo
  · rw [←h33]
    exact hhi

#print axioms exp_neg_alternating33_34_sharp
end GPT6WitnessBridge
