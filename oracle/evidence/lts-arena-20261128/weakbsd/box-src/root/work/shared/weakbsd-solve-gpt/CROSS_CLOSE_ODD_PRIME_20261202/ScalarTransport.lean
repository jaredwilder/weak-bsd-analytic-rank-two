import ResidualScalar
import ResidualExact
/-! Transport the exhaustive local F3 matrix classification to a genuine
two-dimensional representation, then to the actual elliptic 3-torsion. -/
namespace CrossCloseF3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def matrixOf (f : V →ₗ[ZMod 3] V) : M :=
  (((f (1,0)).1,(f (0,1)).1),((f (1,0)).2,(f (0,1)).2))

theorem matrixOf_act (f : V →ₗ[ZMod 3] V) (v : V) :
    act (matrixOf f) v=f v := by
  have hv : v=v.1 • ((1,0):V)+v.2 • ((0,1):V) := by
    rcases v with ⟨x,y⟩
    apply Prod.ext <;> simp
  conv_rhs => rw [hv,map_add,map_smul,map_smul]
  apply Prod.ext <;> simp [act,matrixOf,mul_comm]

variable {G T : Type} [Group G] [AddCommGroup T] [Module (ZMod 3) T]
  [DistribMulAction G T] [SMulCommClass G (ZMod 3) T]
variable (e : T ≃ₗ[ZMod 3] V)

def matrixRep (g : G) : M :=
  matrixOf (e.toLinearMap.comp ((DistribMulAction.toLinearMap (ZMod 3) T g).comp
    e.symm.toLinearMap))

theorem matrixRep_act (g : G) (v : V) :
    act (matrixRep e g) v=e (g • e.symm v) := by
  rw [matrixRep,matrixOf_act]
  rfl

include e in
theorem scalar_exists_of_no_line
    (hn : ∀ t : T, t≠0 → ¬ (∀ g : G, g • t=t ∨ g • t= -t)) :
    ∃ g : G, ∀ t : T, g • t= -t := by
  have h1 : matrixRep e (1:G)=I := by
    apply act_inj
    intro v
    rw [matrixRep_act,I_act,one_smul,e.apply_symm_apply]
  have hm (g h : G) : matrixRep e (g*h)=mul (matrixRep e g) (matrixRep e h) := by
    apply act_inj
    intro v
    rw [mul_act,matrixRep_act,matrixRep_act,matrixRep_act,mul_smul,e.symm_apply_apply]
  have hg (g : G) : good (matrixRep e g) := by
    intro v hv hz
    rw [matrixRep_act] at hz
    have hh : g • e.symm v=0 := e.injective (by simpa using hz)
    have h0 : e.symm v=0 := by
      have hh' := congrArg (fun t : T => g⁻¹ • t) hh
      simpa using hh'
    apply hv
    exact e.symm.injective (by simpa using h0)
  rcases scalar_or_stable_line (matrixRep e) h1 hm hg with ⟨g,hs⟩|⟨v,hv,hs⟩
  · refine ⟨g,fun t => e.injective ?_⟩
    have hh := congrArg (fun A => act A (e t)) hs
    rw [matrixRep_act,e.symm_apply_apply,negI_act] at hh
    simpa using hh
  · exfalso
    apply hn (e.symm v) (by intro h; exact hv (e.symm.injective (by simpa using h)))
    intro g
    rcases hs g with h|h
    · left
      apply e.injective
      rw [e.apply_symm_apply]
      simpa only [matrixRep_act] using h
    · right
      apply e.injective
      rw [map_neg,e.apply_symm_apply]
      simpa only [matrixRep_act] using h

#print axioms matrixOf_act
#print axioms scalar_exists_of_no_line
end CrossCloseF3

namespace CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [DecidableEq k] [DecidableEq L] [IsAlgClosed L]
variable (b : k)
abbrev T3 := torsion ((curve b).toAffine.baseChange L).Point 3

theorem base_torsion_card (hb : b≠0) :
    Nat.card (T3 (L:=L) b)=9 := by
  change Nat.card (torsion ((curve b).toAffine.baseChange L).Point 3)=9
  rw [base_curve_eq b]
  exact torsion_card_nine _ (by simpa using (algebraMap k L).injective.ne hb)

theorem base_torsion_dim (hb : b≠0) :
    Module.finrank (ZMod 3) (T3 (L:=L) b)=2 := by
  have hc := base_torsion_card (L:=L) b hb
  haveI : Finite (T3 (L:=L) b) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  haveI : Module.Finite (ZMod 3) (T3 (L:=L) b) := Module.Finite.of_finite
  have he := Module.natCard_eq_pow_finrank (K:=ZMod 3) (V:=T3 (L:=L) b)
  rw [hc,Nat.card_zmod] at he
  apply Nat.pow_right_injective (by decide : 1<(3:ℕ))
  simpa using he.symm

theorem actual_scalar_minus_one (hb : b≠0) (h3 : ¬IsSquare (3:k)) :
    ∃ g : L ≃ₐ[k] L, ∀ t : T3 (L:=L) b, g • t= -t := by
  have hc := base_torsion_card (L:=L) b hb
  haveI : Finite (T3 (L:=L) b) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  haveI : Module.Finite (ZMod 3) (T3 (L:=L) b) := Module.Finite.of_finite
  have hvdim : Module.finrank (ZMod 3) CrossCloseF3.V = 2 := by
    change Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2
    rw [Module.finrank_prod,Module.finrank_self]
  let e : T3 (L:=L) b ≃ₗ[ZMod 3] CrossCloseF3.V :=
    LinearEquiv.ofFinrankEq _ _ ((base_torsion_dim (L:=L) b hb).trans hvdim.symm)
  apply CrossCloseF3.scalar_exists_of_no_line (G:=(L ≃ₐ[k] L)) e
  intro t ht hs
  have ht0 : t.val≠0 := by intro h; exact ht (Subtype.ext h)
  apply no_stable_three_line (L:=L) b hb h3 t.val t.property ht0
  intro g
  rcases hs g with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

#print axioms base_torsion_card
#print axioms base_torsion_dim
#print axioms actual_scalar_minus_one
end CrossCloseOdd
