import ActualK31Seed
import Mathlib
/-! Genuine absence of K31-rational 3-torsion, using the previously
proved actual scalar minus-one Galois element. No assumptions on the
arithmetic rank or unknown Heegner trace. -/
namespace BSDSeedSaturation
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseOdd CrossCloseHeegner31
set_option maxHeartbeats 10000000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_K31_no_three_torsion (P:MW31) (hp:3 • P=0) : P=0 := by
  let f := rationalFixedHom (K:=L31) E31
  let U := f P
  have ht : 3 • U.val=0 := by
    have hh := congrArg Subtype.val (show 3 • f P=0 by rw [←map_nsmul,hp,map_zero])
    exact hh
  let V : T := ⟨U.val, ht⟩
  obtain ⟨g,hg⟩:=heegner_residual_scalar
  have hfix : g • V=V := by
    apply Subtype.ext
    exact U.property g
  have hn : V = -V := hfix.symm.trans (hg V)
  have h2 : (2:ℕ) • V=0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hn
  have h3 : (3:ℕ) • V=0 := by
    apply Subtype.ext
    exact V.property
  have hv : V=0 := by
    rw [three_nsmul,←two_nsmul,h2,add_zero] at h3
    exact h3
  apply rationalFixed_injective (K:=L31) E31
  apply Subtype.ext
  change (f P).val = (f 0).val
  rw [map_zero]
  exact congrArg (fun x : T => x.val) hv

theorem actual_K31_three_mul_injective : Function.Injective (fun P:MW31 => 3 • P) := by
  intro P Q h
  change 3 • P = 3 • Q at h
  apply sub_eq_zero.mp
  apply actual_K31_no_three_torsion
  rw [nsmul_sub,h,sub_self]

theorem actual_K31_three_power_mul_injective (k:ℕ) :
    Function.Injective (fun P:MW31 => (3^k:ℕ) • P) := by
  induction k with
  | zero => intro P Q h; simpa using h
  | succ k ih =>
    intro P Q h
    apply ih
    apply actual_K31_three_mul_injective
    simpa [pow_succ,mul_nsmul] using h

/-- An exact conjugation sign survives saturation whenever the original
point has that sign. This is general and uses injectivity of multiplication
by 3^k, not an arbitrary selection of a division point. -/
theorem signed_division_preserved {A:Type} [AddCommGroup A]
    (f:A→+A) (k:ℕ) (hinj:Function.Injective (fun P:A => (3^k:ℕ) • P))
    (P Q:A) (hQ:(3^k:ℕ) • Q=P) (s:ℤ) (hs:f P=s • P) :
    f Q=s • Q := by
  apply hinj
  change (3^k:ℕ) • f Q = (3^k:ℕ) • (s • Q)
  rw [←map_nsmul,hQ,smul_comm,hQ,hs]

#print axioms actual_K31_no_three_torsion
#print axioms actual_K31_three_mul_injective
#print axioms actual_K31_three_power_mul_injective
#print axioms signed_division_preserved
end
end BSDSeedSaturation
