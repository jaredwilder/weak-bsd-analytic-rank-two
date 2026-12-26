-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Integrality

open OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- the period group of a newform at level N: the Z-span of its Gamma1(N) symbols (its period lattice). -/
def periodGroup (f : Newform) (N : ℕ) : AddSubgroup ℂ :=
  AddSubgroup.closure {z | ∃ δ ∈ Gamma1 N, symbol δ f = z}

/-- Rung 5 integrality, from the library's Manin trick: for a prime p = 1 mod N, every cusp symbol
times (a_p - (p+1)) is a period. The denominator does not depend on the cusp or on the level p^n. -/
theorem symbol_mul_mem_periodGroup {p N : ℕ} (hp : p.Prime) (hc : (p : ZMod N) = 1) (f : Newform)
    (hN : f.level ∣ N) (γ : SL(2, ℤ)) :
    (f.a p - (p + 1)) * symbol γ f ∈ periodGroup f N := by
  obtain ⟨δ, hδ, h⟩ := Transport.manin hp hc γ
  rw [h f hN]
  exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure ⟨δ i, hδ i, rfl⟩)

/-- the auxiliary primes exist in every range (Dirichlet for the class 1 mod N). -/
theorem exists_aux_prime (N k : ℕ) [NeZero N] : ∃ p, p.Prime ∧ k < p ∧ (p : ZMod N) = 1 := by
  obtain ⟨p, hkp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := N) isUnit_one k
  exact ⟨p, hp, hkp, hmod⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Integrality

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.Integrality.symbol_mul_mem_periodGroup
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.Integrality.exists_aux_prime
