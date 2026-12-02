import DescentCore
import FearlessDual
import Mathlib
/-! Genuine finite Mordell--Weil quotient lower bound at any prime, and
its incompatibility with a nonzero seed satisfying two-prime descent.
The localization and reciprocity hypotheses must be instantiated on
actual Galois cohomology in a separate proof. -/
namespace CrossCloseDescent
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

def quotientMod (A : Type) [AddCommGroup A] (p : ℕ) :=
  A ⧸ (nsmulAddMonoidHom (α := A) p).range

theorem quotient_card_lower (A : Type) [AddCommGroup A] [Module.Finite ℤ A]
    (p : ℕ) : p ^ Module.finrank ℤ A ≤ Nat.card (quotientMod A p) := by
  change _ ≤ (nsmulAddMonoidHom (α:=A) p).range.index
  rw [index_range_nsmul_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)

/-- The plus-space and minus-space data are separate; local scalar
coordinates encode the relevant one-dimensional finite and singular
eigenspaces. All arithmetic assertions are explicit hypotheses. -/
structure DescentData (F V W P : Type) [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] where
  S : Submodule F V
  T : Submodule F W
  lp : P → V →ₗ[F] F
  lm : P → W →ₗ[F] F
  rp : P → V →ₗ[F] F
  rm : P → W →ₗ[F] F
  c : V
  d : P → W
  e : P → P → V
  seed_mem : c ∈ S
  seed_ne : c ≠ 0
  first : ∀ p, rm p (d p) = lp p c
  second : ∀ p q, p ≠ q → rp q (e p q) = lm q (d p)
  single_rec : ∀ p, ∀ t ∈ T, lm p t * rm p (d p) = 0
  double_rec : ∀ p q, p ≠ q → ∀ s ∈ S,
    lp p s * rp p (e p q) + lp q s * rp q (e p q) = 0
  select_opposite : ∀ t ∈ T, t ≠ 0 → ∃ p, lp p c ≠ 0 ∧ lm p t ≠ 0
  select_first : ∀ s ∈ S, s ∉ Submodule.span F ({c} : Set V) →
    ∃ p, lp p c ≠ 0 ∧ lp p s = 0
  select_second : ∀ p s, s ∈ S → s ≠ 0 → d p ≠ 0 →
    ∃ q, p ≠ q ∧ lp q s ≠ 0 ∧ lm q (d p) ≠ 0

variable {F V W P : Type} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem DescentData.opposite (D : DescentData F V W P) : D.T = ⊥ :=
  opposite_zero D.T D.lp D.lm D.rm D.c D.d D.first D.single_rec D.select_opposite

theorem DescentData.same (D : DescentData F V W P) :
    D.S = Submodule.span F ({D.c} : Set V) :=
  same_eq_seed D.S D.lp D.lm D.rp D.rm D.c D.d D.e D.seed_mem D.first D.second
    D.double_rec D.select_first D.select_second

theorem DescentData.seed_surjection (D : DescentData F V W P) :
    ∃ f : F → D.S, Function.Surjective f := by
  let f : F → D.S := fun a => ⟨a • D.c, D.S.smul_mem a D.seed_mem⟩
  refine ⟨f,?_⟩
  intro s
  have hs : s.val ∈ Submodule.span F ({D.c} : Set V) := by
    rw [← D.same]
    exact s.property
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨a,Subtype.ext ha⟩

theorem DescentData.card_same {p : ℕ} [Fact p.Prime] {V W P : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (D : DescentData (ZMod p) V W P) :
    Nat.card D.S = p := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let f : ZMod p → D.S := fun a => ⟨a • D.c,D.S.smul_mem a D.seed_mem⟩
  have hs : Function.Surjective f := by
    intro s
    have hh : s.val ∈ Submodule.span (ZMod p) ({D.c} : Set V) := by
      rw [← D.same]
      exact s.property
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hh
    exact ⟨a,Subtype.ext ha⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : a • D.c = b • D.c := congrArg Subtype.val hab
    have hz : (a-b) • D.c = 0 := by rw [sub_smul,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right D.seed_ne)
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans (Nat.card_zmod p)

/-- Kummer injection into the same-sign Selmer sector plus two-prime
descent bounds the genuine Mordell--Weil rank at ANY prime. -/
theorem rank_le_one_of_descent (A : Type) [AddCommGroup A] [Module.Finite ℤ A]
    {p : ℕ} [Fact p.Prime] {V W P : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (D : DescentData (ZMod p) V W P)
    (kummer : quotientMod A p → D.S) (hk : Function.Injective kummer) :
    Module.finrank ℤ A ≤ 1 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨f,hf⟩ := D.seed_surjection
  haveI : Finite D.S := Finite.of_surjective f hf
  have h := (quotient_card_lower A p).trans (Nat.card_le_card_of_injective kummer hk)
  rw [D.card_same] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (by simpa only [pow_one] using h)

#print axioms quotient_card_lower
#print axioms DescentData.opposite
#print axioms DescentData.same
#print axioms DescentData.seed_surjection
#print axioms DescentData.card_same
#print axioms rank_le_one_of_descent
end CrossCloseDescent
