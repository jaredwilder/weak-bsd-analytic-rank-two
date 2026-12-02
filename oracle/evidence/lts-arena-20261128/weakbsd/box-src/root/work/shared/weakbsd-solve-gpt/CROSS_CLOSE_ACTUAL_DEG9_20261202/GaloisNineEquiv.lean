import ContinuousNineQuotient
/-! Real finite degree-nine Galois quotient, with explicit Galois
equivalence to the original two scalar characters. -/
namespace CrossCloseNine
open NumberField
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {K L : Type*} [Field K] [NumberField K]
  [Field L] [Algebra K L] [IsGalois K L]

def galNineEquiv (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    (quotientField h ≃ₐ[K] quotientField h) ≃* Pair3 := by
  let J : ClosedSubgroup (L≃ₐ[K]L) :=
    ⟨h.ker,Subgroup.isClosed_of_isOpen _ (quotientField_kernel_open h hc)⟩
  letI : (J:Subgroup (L≃ₐ[K]L)).Normal := MonoidHom.normal_ker h
  exact (InfiniteGalois.normalAutEquivQuotient J).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective h hs)

theorem galNineEquiv_surjective (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    Function.Surjective (galNineEquiv h hc hs) :=
  (galNineEquiv h hc hs).surjective

theorem galNineEquiv_injective (h:(L≃ₐ[K]L)→*Pair3)
    (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) (hs:Function.Surjective h) :
    Function.Injective (galNineEquiv h hc hs) :=
  (galNineEquiv h hc hs).injective

#print axioms galNineEquiv
#print axioms galNineEquiv_surjective
#print axioms galNineEquiv_injective
end
end CrossCloseNine
