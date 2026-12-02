import FearlessAllMultiples
import FearlessUniversalCloseV3
/-! Exact arithmetic Dirichlet series from ALL rational division quotients.
The coefficients are defined without invoking arithmetic rank. -/
namespace FearlessDivisionZeta
open Complex Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def index (A : Type) [AddCommGroup A] (n : ℕ) : ℕ :=
  Nat.card (A ⧸ (zsmulAddGroupHom (α := A) (n:ℤ)).range)
noncomputable def torsion (A : Type) [AddCommGroup A] (n : ℕ) : ℕ :=
  Nat.card (zsmulAddGroupHom (α := A) (n:ℤ)).ker
noncomputable def normalized (A : Type) [AddCommGroup A] (n : ℕ) : ℕ :=
  index A n / torsion A n

theorem torsion_pos (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (n:ℕ) (hn:n≠0) :
    0 < torsion A n := by
  let T := Submodule.torsion ℤ A
  haveI : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let f : (zsmulAddGroupHom (α:=A) (n:ℤ)).ker → T := fun P =>
    ⟨P.1,(Submodule.mem_torsion_iff _).mpr ⟨⟨(n:ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩,P.2⟩⟩
  haveI : Finite (zsmulAddGroupHom (α:=A) (n:ℤ)).ker :=
    Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun x : T => x.val) h))
  unfold torsion
  exact Nat.card_pos

theorem normalized_eq (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (n:ℕ) (hn:n≠0) :
    normalized A n = n^Module.finrank ℤ A := by
  unfold normalized index torsion
  rw [FearlessAllMultiples.index_exact A n hn]
  exact Nat.mul_div_cancel _ (torsion_pos A n hn)

noncomputable def coeff (A : Type) [AddCommGroup A] (n:ℕ) : ℂ := normalized A n

theorem term_eq (A:Type) [AddCommGroup A] [Module.Finite ℤ A] (s:ℂ) (n:ℕ) :
    LSeries.term (coeff A) s n = LSeries.term (fun _=>1) (s-(Module.finrank ℤ A:ℂ)) n := by
  by_cases hn : n=0
  · subst n; simp
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,coeff,normalized_eq A n hn,Nat.cast_pow]
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn
  rw [Complex.cpow_sub _ _ hnC,Complex.cpow_natCast]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]

theorem summable_iff (A:Type) [AddCommGroup A] [Module.Finite ℤ A] (s:ℂ) :
    LSeriesSummable (coeff A) s ↔ 1+(Module.finrank ℤ A:ℝ)<s.re := by
  change Summable (LSeries.term (coeff A) s) ↔ _
  rw [show LSeries.term (coeff A) s = LSeries.term (fun _=>1) (s-(Module.finrank ℤ A:ℂ)) from funext (term_eq A s)]
  change LSeriesSummable (1:ℕ→ℂ) (s-(Module.finrank ℤ A:ℂ)) ↔ _
  rw [LSeriesSummable_one_iff]
  simp
  constructor <;> intro h <;> linarith

theorem arithmetic_series (A:Type) [AddCommGroup A] [Module.Finite ℤ A] (s:ℂ)
    (hs : 1+(Module.finrank ℤ A:ℝ)<s.re) :
    LSeries (coeff A) s = riemannZeta (s-(Module.finrank ℤ A:ℂ)) := by
  unfold LSeries
  simp_rw [term_eq A s]
  change LSeries (1:ℕ→ℂ) (s-(Module.finrank ℤ A:ℂ))=_
  rw [← ArithmeticFunction.LSeries_zeta_eq]
  apply ArithmeticFunction.LSeries_zeta_eq_riemannZeta
  simp
  linarith

theorem elliptic_arithmetic_series (E:WeierstrassCurve ℚ) [E.IsElliptic] (s:ℂ) :
    LSeriesSummable (coeff E.toAffine.Point) s ↔ 1+(Module.finrank ℤ E.toAffine.Point:ℝ)<s.re := by
  haveI : Module.Finite ℤ E.toAffine.Point := mordell_weil_Q _
  exact summable_iff _ s

#print axioms torsion_pos
#print axioms normalized_eq
#print axioms term_eq
#print axioms summable_iff
#print axioms arithmetic_series
#print axioms elliptic_arithmetic_series
end FearlessDivisionZeta
