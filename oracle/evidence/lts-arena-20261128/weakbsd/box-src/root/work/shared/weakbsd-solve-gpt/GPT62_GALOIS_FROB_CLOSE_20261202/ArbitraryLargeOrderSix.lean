import GlobalFrobOrderSix
/-! Arbitrarily large rational-residue-degree-one primes realizing a true
arithmetic order-six Frobenius or its inverse, without Chebotarev. -/
namespace GPT62GeneralFrob
open NumberField IntermediateField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
include ho

theorem arbitrarily_large_global_order_six_frobenius (B : ℕ) :
  ∃ (p : P (K E g)) (q : P E),
    B < absNorm p.asIdeal ∧
    p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
    p.asIdeal.ramificationIdxIn (O E) = 1 ∧
    q.asIdeal.under (O (K E g)) = p.asIdeal ∧
    (IsArithFrobAt (O ℚ) g q.asIdeal ∨
      IsArithFrobAt (O ℚ) g⁻¹ q.asIdeal) := by
  let S : Set (P (K E g)) :=
    {p | p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
        p.asIdeal.ramificationIdxIn (O E) = 1 ∧
        ∃ (q : P E), q.asIdeal.under (O (K E g)) = p.asIdeal ∧
          (IsArithFrobAt (O ℚ) g q.asIdeal ∨ IsArithFrobAt (O ℚ) g⁻¹ q.asIdeal)}
  have hs : ¬ S.Finite := infinitely_actual_global_order_six_frobenius E g ho
  have hbounded : ({p : P (K E g) | absNorm p.asIdeal ≤ B}).Finite := by
    apply Set.Finite.preimage (f:=fun p : P (K E g) => p.asIdeal) _
      (Ideal.finite_setOfPred_absNorm_le B)
    exact fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h
  have hex : ∃ p : P (K E g), p ∈ S ∧ B < absNorm p.asIdeal := by
    by_contra hn
    push_neg at hn
    apply hs
    apply hbounded.subset
    intro p hp
    exact hn p hp
  obtain ⟨p,hp,hlarge⟩ := hex
  rcases hp with ⟨hdeg,hunram,q,hbelow,hFrob⟩
  exact ⟨p,q,hlarge,hdeg,hunram,hbelow,hFrob⟩

#print axioms arbitrarily_large_global_order_six_frobenius
end
end GPT62GeneralFrob
