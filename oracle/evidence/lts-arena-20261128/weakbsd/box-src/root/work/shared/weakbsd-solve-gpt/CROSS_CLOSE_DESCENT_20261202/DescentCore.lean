import Mathlib
/-! Linear-algebraic heart of the two-prime Euler-system descent.
Local Tate reciprocity and localization existence are explicit premises,
not proved by this module. The deduction does not assume a rank bound. -/
namespace CrossCloseDescent
variable {F V W P : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (S : Submodule F V) (T : Submodule F W)
variable (lp : P → V →ₗ[F] F) (lm : P → W →ₗ[F] F)
variable (rp : P → V →ₗ[F] F) (rm : P → W →ₗ[F] F)
variable (c : V) (d : P → W) (e : P → P → V)

/-- Single-prime descent eliminates the opposite eigenspace, provided
localizations simultaneously detect a nonzero seed and any nonzero
opposite-sign Selmer element. -/
theorem opposite_zero
    (hfirst : ∀ p, rm p (d p) = lp p c)
    (hrec : ∀ p, ∀ t ∈ T, lm p t * rm p (d p) = 0)
    (hselect : ∀ t ∈ T, t ≠ 0 → ∃ p, lp p c ≠ 0 ∧ lm p t ≠ 0) :
    T = ⊥ := by
  apply le_antisymm _ bot_le
  intro t ht
  change t = 0
  by_contra hn
  obtain ⟨p,hc,ht'⟩ := hselect t ht hn
  exact (mul_ne_zero ht' (by rwa [hfirst])) (hrec p t ht)

/-- Two-prime reciprocity excludes a class outside the seed line.
The first prime kills the test class but detects the seed, hence its
derived class is nonzero. The second detects the test and derived class.
The two-prime reciprocity sum then has exactly one nonzero term. -/
theorem same_le_seed
    (hc : c ∈ S)
    (hfirst : ∀ p, rm p (d p) = lp p c)
    (hsecond : ∀ p q, p ≠ q → rp q (e p q) = lm q (d p))
    (hrec : ∀ p q, p ≠ q → ∀ s ∈ S,
      lp p s * rp p (e p q) + lp q s * rp q (e p q) = 0)
    (hselect1 : ∀ s ∈ S, s ∉ Submodule.span F ({c} : Set V) →
      ∃ p, lp p c ≠ 0 ∧ lp p s = 0)
    (hselect2 : ∀ p s, s ∈ S → s ≠ 0 → d p ≠ 0 →
      ∃ q, p ≠ q ∧ lp q s ≠ 0 ∧ lm q (d p) ≠ 0) :
    S ≤ Submodule.span F ({c} : Set V) := by
  intro s hs
  by_contra hn
  have hs0 : s ≠ 0 := by
    intro hz
    subst s
    exact hn (Submodule.zero_mem _)
  obtain ⟨p,hp,hps⟩ := hselect1 s hs hn
  have hd : d p ≠ 0 := by
    intro hz
    have hh := hfirst p
    rw [hz,map_zero] at hh
    exact hp hh.symm
  obtain ⟨q,hpq,hqs,hqd⟩ := hselect2 p s hs hs0 hd
  have hr := hrec p q hpq s hs
  rw [hps,zero_mul,zero_add,hsecond p q hpq] at hr
  exact (mul_ne_zero hqs hqd) hr

theorem same_eq_seed
    (hc : c ∈ S)
    (hfirst : ∀ p, rm p (d p) = lp p c)
    (hsecond : ∀ p q, p ≠ q → rp q (e p q) = lm q (d p))
    (hrec : ∀ p q, p ≠ q → ∀ s ∈ S,
      lp p s * rp p (e p q) + lp q s * rp q (e p q) = 0)
    (hselect1 : ∀ s ∈ S, s ∉ Submodule.span F ({c} : Set V) →
      ∃ p, lp p c ≠ 0 ∧ lp p s = 0)
    (hselect2 : ∀ p s, s ∈ S → s ≠ 0 → d p ≠ 0 →
      ∃ q, p ≠ q ∧ lp q s ≠ 0 ∧ lm q (d p) ≠ 0) :
    S = Submodule.span F ({c} : Set V) := by
  apply le_antisymm (same_le_seed S lp lm rp rm c d e hc hfirst hsecond hrec hselect1 hselect2)
  exact Submodule.span_le.mpr (by simpa using hc)

#print axioms opposite_zero
#print axioms same_le_seed
#print axioms same_eq_seed
end CrossCloseDescent
