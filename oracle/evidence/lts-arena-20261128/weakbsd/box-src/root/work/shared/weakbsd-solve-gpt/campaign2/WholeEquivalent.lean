import Controls
/-! Full-target equivalence with a finite-correction prime-power certificate. -/
namespace Campaign2
open Complex Filter
open scoped Topology

def CorrectedPrimeResidueLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ)
      (SP SQ : Finset ℕ) (l : Filter ℂ),
      (∀ n ∉ SP, P n = 0) ∧ (∀ n ∉ SQ, Q n = 0) ∧
      LSeries P 1 ≠ 0 ∧ LSeries Q 1 ≠ 0 ∧ Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z) ∧
      B.IsMultiplicative ∧ P.IsMultiplicative ∧ Q.IsMultiplicative ∧
      (∀ p k : ℕ, p.Prime →
        ((E.LFunction : ArithmeticFunction ℂ)*Q) (p^k) = (B*P) (p^k)) ∧
      l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
      ∀ᶠ z in l, |((z-1)*logDeriv M z).re - (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2

theorem whole_iff_corrected_prime_residue :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔ CorrectedPrimeResidueLaw := by
  constructor
  · intro h E hE
    obtain ⟨L,l,hl0,hl,hL,hb⟩ := (weakBSD_iff_sparse_residue_band E).mp (h E)
    let B : ArithmeticFunction ℂ := E.LFunction
    have hm : B.IsMultiplicative :=
      (GPT62RationalEulerMult.elliptic_euler_mult E).intCast
    have h1 : LSeries (1 : ArithmeticFunction ℂ) 1 ≠ 0 := by
      change LSeries (fun n ↦ (1 : ArithmeticFunction ℂ) n) 1 ≠ 0
      rw [ArithmeticFunction.one_eq_delta, LSeries_delta]
      exact one_ne_zero
    refine ⟨L,B,1,1,{1},{1},l,?_,?_,h1,h1,hL.1,?_,hm,
      ArithmeticFunction.isMultiplicative_one,ArithmeticFunction.isMultiplicative_one,
      ?_,hl0,hl,hb⟩
    · intro n hn
      exact ArithmeticFunction.one_apply_ne (by simpa using hn)
    · intro n hn
      exact ArithmeticFunction.one_apply_ne (by simpa using hn)
    · intro z hz
      exact ⟨GPTAbsoluteConvergence E z (by linarith),hL.2 z (by linarith)⟩
    · intro p k hp
      rfl
  · intro h E hE
    obtain ⟨M,B,P,Q,SP,SQ,l,hP,hQ,hP0,hQ0,hM,hB,hmB,hmP,hmQ,hpow,hl0,hl,hb⟩ := h E
    letI := hl0
    exact close_from_corrected_prime_residue E M B P Q SP SQ hP hQ hP0 hQ0 hM hB
      hmB hmP hmQ hpow l hl hb

#print axioms whole_iff_corrected_prime_residue
end Campaign2
