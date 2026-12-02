import FormalConjectures.Millennium.BSD
import Mathlib
/-! Elliptic local Euler factor at number-field prime ideals. -/
open NumberField IsDedekindDomain
open scoped NumberField

namespace GPT6WeakBSD
example {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) := by
  letI : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using
    (Fintype.isPrimePow_card_of_field
      (α := IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
end GPT6WeakBSD
