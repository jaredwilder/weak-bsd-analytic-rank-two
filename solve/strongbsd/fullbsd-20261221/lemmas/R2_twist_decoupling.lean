import Mathlib

/-!
# First shot at the rank ≥ 2 wall (`M8b2_rank_ge_two_rationality`)

Obligation Master, /kbk process set 3 round 3 (2026-12-21), from Gemini ASK-4's best bet
(higher Gross–Zagier through a quadratic twist; first target Jared Wilder's CM congruent-number curve E34).

At rank 2, `L(E,s)` has a double zero at `s = 1` (OpenAI weak BSD).  For a quadratic field `K = ℚ(√D)` with
`L(E^D, 1) ≠ 0`, Artin factorization gives `L(E_K, s) = L(E, s) · L(E^D, s)`.  The Leibniz rule at a double zero
then DECOUPLES the second derivative: `L''(E_K, 1) = L''(E, 1) · L(E^D, 1)`.  That is proved here in full.

So rank-2 rationality `M8b2` reduces, on the kernel, to ONE identity for the base-changed curve:
`L''(E_K, 1) = c · Ω(E) · Reg(E) · L(E^D, 1)` with `c ∈ ℚ` (`M8b2_of_twisted_identity`).  That identity is the
true frontier (a number-field higher Gross–Zagier formula); the twist's own rationality (`M8a` on `E^D`) and the
period comparison are folded into `c`.  `L_D` stays a variable function: Mathlib at d13f23b7 has no
`WeierstrassCurve.quadraticTwist`.
-/

namespace FullBSDQ.Frontier

/-- Leibniz at a double zero: if `f` vanishes to order ≥ 2 at `s₀`, then `(f * g)''(s₀) = f''(s₀) · g(s₀)`. -/
theorem deriv2_mul_of_double_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {s₀ : ℂ} (h0 : f s₀ = 0) (h1 : deriv f s₀ = 0) :
    deriv (deriv (f * g)) s₀ = deriv (deriv f) s₀ * g s₀ := by
  have hd : deriv (f * g) = fun s => deriv f s * g s + f s * deriv g s := by
    funext s
    exact deriv_mul (hf s) (hg s)
  have hf' : Differentiable ℂ (deriv f) := hf.deriv
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have H : HasDerivAt (fun s => deriv f s * g s + f s * deriv g s)
      ((deriv (deriv f) s₀ * g s₀ + deriv f s₀ * deriv g s₀) +
        (deriv f s₀ * deriv g s₀ + f s₀ * deriv (deriv g) s₀)) s₀ :=
    ((hf' s₀).hasDerivAt.mul (hg s₀).hasDerivAt).add ((hf s₀).hasDerivAt.mul (hg' s₀).hasDerivAt)
  rw [hd]
  refine H.deriv.trans ?_
  simp [h0, h1]

/-- Rank-2 rationality from ONE twisted identity.  `L` = L(E, s) (double zero at 1), `LD` = L(E^D, s)
    (nonzero at 1).  If `L''(E_K, 1) = (L·LD)''(1)` is a rational multiple of `Ω · Reg · L(E^D, 1)`, then the
    leading coefficient `L''(E,1)/2!` is a rational multiple of `Ω · Reg`: exactly the shape of `M8b2`. -/
theorem M8b2_of_twisted_identity (L LD : ℂ → ℂ) (hL : Differentiable ℂ L) (hLD : Differentiable ℂ LD)
    (h0 : L 1 = 0) (h1 : deriv L 1 = 0) (hD : LD 1 ≠ 0) (Ω Reg : ℝ)
    (hGZ : ∃ c : ℚ, deriv (deriv (L * LD)) 1 = (c : ℂ) * (Ω : ℂ) * (Reg : ℂ) * LD 1) :
    ∃ q : ℚ, deriv (deriv L) 1 / 2 = (q : ℂ) * (Ω : ℂ) * (Reg : ℂ) := by
  obtain ⟨c, hc⟩ := hGZ
  rw [deriv2_mul_of_double_zero hL hLD h0 h1] at hc
  have hL2 : deriv (deriv L) 1 = (c : ℂ) * (Ω : ℂ) * (Reg : ℂ) := mul_right_cancel₀ hD hc
  refine ⟨c / 2, ?_⟩
  rw [hL2]
  push_cast
  ring

/-- Control: the decoupling on an explicit double zero, `f = (s-1)^2`, `g = s + 1`:
    `(f g)''(1) = 2 · 2 = 4 = f''(1) · g(1)`. -/
example : deriv (deriv ((fun s : ℂ => (s - 1) ^ 2) * fun s => s + 1)) 1 =
    deriv (deriv fun s : ℂ => (s - 1) ^ 2) 1 * ((fun s : ℂ => s + 1) 1) :=
  deriv2_mul_of_double_zero (by fun_prop) (by fun_prop) (by norm_num) (by
    have : deriv (fun s : ℂ => (s - 1) ^ 2) = fun s => 2 * (s - 1) := by
      funext s
      have := ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℂ))).pow 2
      simpa using this.deriv
    rw [this]; norm_num)

end FullBSDQ.Frontier
