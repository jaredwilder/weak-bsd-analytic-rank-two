import PrimeCubicAvoid
/-! Remove ramified lower primes in the cubic extension selection.
An arbitrary finite exceptional set of base primes has only finitely
many prime ideals above it in an intermediate finite extension. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K L : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

def overBad (B : Set (P K)) : Set (P L) :=
  {q | below K L q ∈ B}

theorem finite_overBad (B:Set (P K)) (hB:B.Finite) :
    (overBad K L B).Finite := by
  let T : Set (P K × Fin (Module.finrank K L)) := B ×ˢ Set.univ
  have hf : T.Finite := hB.prod (Set.finite_univ)
  have he : (overBad K L B) ⊆ (packing K L) ⁻¹' T := by
    intro q hq
    change below K L q ∈ B at hq
    exact ⟨hq,Set.mem_univ _⟩
  apply (Set.Finite.preimage (f := packing K L)
      (fun a ha b hb hab => packing_injective K L hab) hf).subset he

variable (N:Type*) [Field N] [NumberField N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N]

/-- Every finite exceptional set of primes downstairs can be avoided
while retaining a prime degree-one over K, inert and unramified in N/L. -/
theorem infinitely_degree_one_cubic_inert_away
    (hn:Module.finrank L N=3) (B:Set (P K)) (hB:B.Finite) :
    ¬ ({q:P L | q∈goodCubicPrime K L N ∧ below K L q∉B}).Finite := by
  intro hf
  apply infinitely_degree_one_cubic_inert K L N hn
  apply (hf.union (finite_overBad K L B hB)).subset
  intro q hq
  by_cases hb:below K L q∈B
  · exact Or.inr hb
  · exact Or.inl ⟨hq,hb⟩

theorem infinitely_degree_one_cubic_unramified_base
    [IsGalois K L] (hn:Module.finrank L N=3) :
    ¬ ({q:P L | q∈goodCubicPrime K L N ∧
        (below K L q).asIdeal.ramificationIdxIn (O L)=1}).Finite := by
  intro hf
  apply infinitely_degree_one_cubic_inert_away K L N hn
    {p|p.asIdeal.ramificationIdxIn (O L)≠1} (finite_ramified K L)
  apply hf.subset
  intro q hq
  exact ⟨hq.1,by simpa using hq.2⟩

#print axioms finite_overBad
#print axioms infinitely_degree_one_cubic_inert_away
#print axioms infinitely_degree_one_cubic_unramified_base
end
end CrossCloseCubic
