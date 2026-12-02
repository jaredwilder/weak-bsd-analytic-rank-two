import RationalFrobTransport
import CyclicSixGenerator
namespace GPT62GeneralFrob
open NumberField IntermediateField
noncomputable section
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)

theorem gen_restrict : (gen E g).restrictScalars ℚ = g := by
  ext x
  rfl

theorem gen_inverse_restrict : ( (gen E g)⁻¹ ).restrictScalars ℚ = g⁻¹ := by
  rw [←gen_restrict E g]
  rfl

#print axioms gen_restrict
#print axioms gen_inverse_restrict
end
end GPT62GeneralFrob
