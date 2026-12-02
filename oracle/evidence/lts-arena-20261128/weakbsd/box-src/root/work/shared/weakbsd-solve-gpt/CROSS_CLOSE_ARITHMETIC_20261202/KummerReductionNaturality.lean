import E2605LocalKummer
/-! Reduction naturality of the actual finite Kummer evaluation, without
assuming the Frobenius characteristic equation on arbitrary division points. -/
namespace CrossCloseArithmetic
open CrossCloseKummerFp
section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (T : A →+ A) (U : B →+ B) (red : A →+ B) (p : ℕ)
variable (he : ∀ a : A, red (T a) = U (red a))
variable (hdiv : ∀ b : B, ∃ q : B, p • q = b)
variable (hfix : ∀ b : B, p • b = 0 → U b = b)

def fixedReduction (P : fixedEnd T) : fixedEnd U :=
  ⟨red P.val, by
    change U (red P.val) = red P.val
    rw [← he, show T P.val = P.val from P.property]⟩

theorem finiteKummer_reduction_eval (P : fixedEnd T) (Q : A) (hQ : p • Q = P.val) :
    (evalFixed U p hdiv hfix (fixedReduction T U red he P)).val = red (T Q-Q) := by
  let R := fixedReduction T U red he P
  have hr : p • red Q = R.val := by
    change p • red Q = red P.val
    rw [← map_nsmul,hQ]
  change (delta U p R (liftPoint U p hdiv R) (liftPoint_spec U p hdiv R)).val = _
  rw [delta_independent U p hfix _ _ (red Q) _ hr]
  change U (red Q)-red Q = red (T Q-Q)
  rw [map_sub,he]

#print axioms finiteKummer_reduction_eval
end
end CrossCloseArithmetic
