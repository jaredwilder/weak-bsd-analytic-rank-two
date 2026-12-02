import FearlessGlobalRecurrence
import EigenformBridge
import Mathlib
/-! Correctly normalized width-one eigenform interface, with the elliptic
side of the recurrence completely discharged. -/
namespace FearlessCorrectedModularity
open Complex UpperHalfPlane ModularFormClass CongruenceSubgroup
open scoped Real ModularForm CongruenceSubgroup

noncomputable def coeff {N : ℕ} (f : CuspForm (Gamma0 N) 2) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

def CorrectEigenform (E : WeierstrassCurve ℚ) (N : ℕ)
    (f : CuspForm (Gamma0 N) 2) : Prop :=
  coeff f 1 = 1 ∧
  (∀ m n, m.Coprime n → coeff f (m*n) = coeff f m * coeff f n) ∧
  (∀ p : ℕ, p.Prime → coeff f p = (E.LFunction p : ℂ)) ∧
  ∀ p k (hp : p.Prime), coeff f (p^(k+2)) =
    coeff f p * coeff f (p^(k+1)) -
      (FearlessGlobalRecurrence.quadratic E p hp : ℂ) * coeff f (p^k)

def CorrectModularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (f : CuspForm (Gamma0 N) 2), 0 < N ∧ CorrectEigenform E N f

theorem corrected_prime_powers (E : WeierstrassCurve ℚ) (N : ℕ)
    (f : CuspForm (Gamma0 N) 2) (hf : CorrectEigenform E N f)
    (p k : ℕ) (hp : p.Prime) :
    coeff f (p^k) = (E.LFunction (p^k) : ℂ) := by
  obtain ⟨hone,hcop,hprime,hrec⟩ := hf
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero]
    rw [hone,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one]
    norm_num
  | one => simpa only [pow_one] using hprime p hp
  | more k hk0 hk1 =>
    rw [hrec p k hp,hprime p hp,hk0,hk1]
    exact_mod_cast (FearlessGlobalRecurrence.global_recurrence E p k hp).symm

theorem continuation_from_corrected_form (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) (hN : 0 < N) (f : CuspForm (Gamma0 N) 2)
    (hf : CorrectEigenform E N f) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  letI : NeZero N := ⟨hN.ne'⟩
  apply GPT6CampaignEigenform.continuation_from_eigenform_prime_powers E f
  · rw [strictWidthInfty_Gamma0]; exact hf.1
  · intro m n hmn
    rw [strictWidthInfty_Gamma0]
    exact hf.2.1 m n hmn
  · intro p k hp
    rw [strictWidthInfty_Gamma0]
    exact (corrected_prime_powers E N f hf p k hp).symm

theorem all_continuations (h : CorrectModularity) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  intro E hE
  obtain ⟨N,f,hN,hf⟩ := h E
  exact continuation_from_corrected_form E N hN f hf

#print axioms corrected_prime_powers
#print axioms continuation_from_corrected_form
#print axioms all_continuations
end FearlessCorrectedModularity
