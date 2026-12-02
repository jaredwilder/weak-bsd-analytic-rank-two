import LocalOrientation71
namespace GPT6AlternateCM71
theorem orientation_surjective : Function.Surjective evalRoot71 := by
  intro x
  refine ⟨(x.val : CMOrder71), ?_⟩
  simp [evalRoot71]
noncomputable def orientation_quotient :
    CMOrder71 ⧸ conductorOrientation71 ≃+* ZMod 217152800 :=
  RingHom.quotientKerEquivOfSurjective orientation_surjective

theorem orientation_exact_generators :
    conductorOrientation71 = Ideal.span {(217152800 : CMOrder71), omega71 - (105472587 : CMOrder71)} := by
  apply le_antisymm
  · intro z hz
    change evalRoot71 z = 0 at hz
    change (z.re : ZMod 217152800) + (root71 : ZMod 217152800) * (z.im : ZMod 217152800) = 0 at hz
    have hcast : ((z.re + 105472587 * z.im : ℤ) : ZMod 217152800) = 0 := by
      push_cast
      exact hz
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    let I : Ideal CMOrder71 := Ideal.span {(217152800 : CMOrder71), omega71 - (105472587 : CMOrder71)}
    have h1 : (217152800 : CMOrder71) ∈ I := Ideal.subset_span (by simp)
    have h2 : omega71 - (105472587 : CMOrder71) ∈ I := Ideal.subset_span (by simp)
    have he : z = (k : CMOrder71) * 217152800 + (z.im : CMOrder71) * (omega71 - 105472587) := by
      apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, omega71, show (217152800 : CMOrder71).re = 217152800 by rfl, show (217152800 : CMOrder71).im = 0 by rfl, show (105472587 : CMOrder71).re = 105472587 by rfl, show (105472587 : CMOrder71).im = 0 by rfl] <;> omega
    rw [he]
    exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl <;> change evalRoot71 _ = 0 <;> decide +kernel
#print axioms orientation_surjective
#print axioms orientation_quotient
#print axioms orientation_exact_generators
end GPT6AlternateCM71
