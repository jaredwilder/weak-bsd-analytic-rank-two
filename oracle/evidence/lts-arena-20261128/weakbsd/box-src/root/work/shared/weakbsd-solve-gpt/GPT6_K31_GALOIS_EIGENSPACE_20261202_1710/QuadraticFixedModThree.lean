import ActualK31SeedTest
import K31RationalThreeTrace
import Mathlib
/-!
Full quadratic Galois descent at the actual mod-3 Mordell–Weil quotient.
Unlike prior rational-quotient injection, this identifies *all* Galois-fixed
mod-3 classes of E(Q(sqrt(-31))) as restrictions of genuine rational points.
The calculation uses the actual trace and 4 ≡ 1 (mod 3), not a cohomology axiom.
-/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
variable (E:Affine ℚ)

abbrev AQ := mod31_3 (A31 E)
abbrev BQ := mod31_3 (B31 E)

def sigmaQuot : BQ E →+ BQ E :=
  QuotientAddGroup.map _ _ (conjPoint31 E) (by
    intro x hx
    obtain ⟨y,rfl⟩ := hx
    exact ⟨conjPoint31 E y,by change 3 • conjPoint31 E y = conjPoint31 E (3 • y); exact (map_nsmul (conjPoint31 E) 3 y).symm⟩)

theorem sigmaQuot_mk (P:B31 E) :
    sigmaQuot E (QuotientAddGroup.mk P)=QuotientAddGroup.mk (conjPoint31 E P) := by
  exact QuotientAddGroup.map_mk ..

theorem sigmaQuot_involutive (x:BQ E) : sigmaQuot E (sigmaQuot E x)=x := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [sigmaQuot_mk,sigmaQuot_mk,conjPoint31_involutive]

theorem sigmaQuot_rational (x:AQ E) :
    sigmaQuot E (quotientEmb31 E x)=quotientEmb31 E x := by
  obtain ⟨P,rfl⟩:=QuotientAddGroup.mk_surjective x
  change sigmaQuot E (QuotientAddGroup.mk (emb31 E P)) = QuotientAddGroup.mk (emb31 E P)
  rw [sigmaQuot_mk,conjPoint31_emb]

theorem quotient_three_annihilated (x:BQ E) : 3 • x=0 := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (3 • P):BQ E)=0
  exact (QuotientAddGroup.eq_zero_iff (3 • P)).mpr ⟨P,rfl⟩

theorem quotient_four_eq_one (x:BQ E) : 4 • x=x := by
  rw [show (4:ℕ)=3+1 by decide,add_nsmul,quotient_three_annihilated,zero_add,one_nsmul]

/-- The actual Galois fixed subspace of E(K31)/3 is precisely E(Q)/3.
Not merely an injective inclusion. -/
theorem sigmaQuot_fixed_iff_rational (x:BQ E) :
    sigmaQuot E x=x ↔ ∃ y:AQ E,quotientEmb31 E y=x := by
  constructor
  · intro hx
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfixed : (QuotientAddGroup.mk (conjPoint31 E P):BQ E)=QuotientAddGroup.mk P := by
      simpa only [sigmaQuot_mk] using hx
    obtain ⟨T,hT⟩:=trace_lift31 E P
    refine ⟨QuotientAddGroup.mk (2 • T),?_⟩
    change QuotientAddGroup.mk (emb31 E (2 • T))=QuotientAddGroup.mk P
    rw [map_nsmul,hT,nsmul_add]
    change 2 • (QuotientAddGroup.mk P:BQ E) +
      2 • (QuotientAddGroup.mk (conjPoint31 E P):BQ E)=QuotientAddGroup.mk P
    rw [hfixed,←two_nsmul,←mul_nsmul]
    exact quotient_four_eq_one E _
  · rintro ⟨y,rfl⟩
    exact sigmaQuot_rational E y

/-- Every mod-3 K31 point canonically decomposes into an invariant
and anti-invariant part. Both parts are actual classes, not an abstract
Galois representation with unverified arithmetic realization. -/
theorem mod_three_galois_eigenspace_decomposition (x:BQ E) :
    ∃ a b:BQ E, sigmaQuot E a=a ∧ sigmaQuot E b= -b ∧ x=a+b := by
  let a:BQ E := 2 • (x+sigmaQuot E x)
  let b:BQ E := 2 • (x-sigmaQuot E x)
  refine ⟨a,b,?_,?_,?_⟩
  · dsimp [a]
    rw [map_nsmul,map_add,sigmaQuot_involutive,add_comm]
  · dsimp [b]
    rw [map_nsmul,map_sub,sigmaQuot_involutive,show sigmaQuot E x-x=-(x-sigmaQuot E x) by abel, neg_nsmul]
  · dsimp [a,b]
    calc
      x = 4 • x := (quotient_four_eq_one E x).symm
      _ = 2 • (x+sigmaQuot E x)+2 • (x-sigmaQuot E x) := by
        rw [show (4:ℕ)=2+2 by decide,add_nsmul,nsmul_add,nsmul_sub]
        abel

#print axioms sigmaQuot_involutive
#print axioms sigmaQuot_rational
#print axioms sigmaQuot_fixed_iff_rational
#print axioms mod_three_galois_eigenspace_decomposition
end
end BSDQuadraticFixed
