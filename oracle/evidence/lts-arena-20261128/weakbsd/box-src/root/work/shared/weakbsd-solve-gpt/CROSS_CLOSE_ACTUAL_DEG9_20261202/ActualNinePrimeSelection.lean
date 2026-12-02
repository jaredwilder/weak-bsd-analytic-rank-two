import GaloisNineLine
/-! Remove arithmetic Frobenius prime-existence assumptions for any
actual continuous surjective pair of cubic Galois characters. This is
a rigorously constructed finite number-field Galois quotient, with
genuine arithmetic Frobenius and one projection zero, other nonzero. -/
namespace CrossCloseNine
open NumberField GPT62Cyclic BSDDegreeOne CrossCloseCubic
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {K L : Type*} [Field K] [NumberField K]
  [Field L] [Algebra K L] [IsGalois K L]

theorem infinitely_primes_separate_continuous_pair
    (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    letI : FiniteDimensional K (quotientField h) := quotientField_finite h hc
    letI : NumberField (quotientField h) := NumberField.of_module_finite K (quotientField h)
    letI : IsGalois K (quotientField h) := quotientField_galois h
    let N := quotientField h
    let H := firstNineLine h hc hs
    ¬ (selectedNormalThreePrime K N H).Finite ∧
    ∀ q∈selectedNormalThreePrime K N H,
      ∃ (Q:P N) (g:N≃ₐ[K]N),
        Q.asIdeal.under (O K) =
            (below K (normalThreeField K N H) q).asIdeal ∧
        IsArithFrobAt (O K) g Q.asIdeal ∧
        firstCharacter (galNineEquiv h hc hs g)=1 ∧
        secondCharacter (galNineEquiv h hc hs g)≠1 := by
  let N := quotientField h
  let H := firstNineLine h hc hs
  letI : FiniteDimensional K N := quotientField_finite h hc
  letI : NumberField N := NumberField.of_module_finite K (quotientField h)
  letI : IsGalois K N := quotientField_galois h
  letI : H.Normal := firstNineLine_normal h hc hs
  have hn : Module.finrank K N=9 := quotientField_degree_nine h hc hs
  have hh : Nat.card H=3 := firstNineLine_card h hc hs
  constructor
  · exact infinitely_frobenius_in_prescribed_normal_three K N H hn hh
  · intro q hq
    obtain ⟨Q,g,hbase,hfrob,hg,ho⟩:=hq.2
    obtain ⟨hfirst,hsecond⟩ :=
      firstNineLine_detects_second h hc hs g hg ho
    exact ⟨Q,g,hbase,hfrob,hfirst,hsecond⟩

#print axioms infinitely_primes_separate_continuous_pair
end
end CrossCloseNine
