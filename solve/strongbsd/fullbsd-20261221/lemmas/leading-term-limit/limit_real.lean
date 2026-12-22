import Mathlib

/-!
The BSD limit's left side is real (12-22, for `Q2a_derivative_form` in fullBSD_Q).
An entire `L` with `conj (L (conj z)) = L z` (the proof's `heq`, from real Dirichlet coefficients)
has every iterated derivative real on the real axis; so `L^{(r)}(1)/r!` is a real number and the
frontier identity is an identity of reals.
-/

open ComplexConjugate

theorem deriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hsym : ∀ z, conj (f (conj z)) = f z) :
    ∀ z, conj (deriv f (conj z)) = deriv f z := by
  intro z
  have h1 : HasDerivAt (fun w => conj (f (conj w))) (conj (deriv f (conj z))) (conj (conj z)) :=
    (hf (conj z)).hasDerivAt.conj_conj
  rw [Complex.conj_conj] at h1
  have hfun : (fun w => conj (f (conj w))) = f := funext hsym
  rw [hfun] at h1
  exact h1.deriv.symm

theorem iteratedDeriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) :
    ∀ z, conj (iteratedDeriv n f (conj z)) = iteratedDeriv n f z := by
  have hcd : ContDiff ℂ ⊤ f := hf.contDiff
  induction n with
  | zero => simpa using hsym
  | succ n ih =>
    have hdn : Differentiable ℂ (iteratedDeriv n f) :=
      hcd.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    intro z
    rw [iteratedDeriv_succ]
    exact deriv_conj_symm hdn ih z

theorem iteratedDeriv_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n f x).im = 0 := by
  have h := iteratedDeriv_conj_symm hf hsym n x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

#print axioms iteratedDeriv_real
