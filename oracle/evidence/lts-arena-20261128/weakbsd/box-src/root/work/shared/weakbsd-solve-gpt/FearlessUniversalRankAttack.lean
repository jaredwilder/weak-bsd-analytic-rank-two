import FearlessUniversalCuspBuild
import FearlessRankCount
import FearlessPrimeOrder
import FearlessDual
/-! Global closure machinery. A rank law is an explicit hypothesis, not a
consequence of the analytic construction. -/
namespace FearlessUniversalRankAttack
open Filter Set MeasureTheory Complex
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def index2 (E : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (E.toAffine.Point ⧸ (zsmulAddGroupHom (α := E.toAffine.Point) 2).range)
noncomputable def torsion2 (E : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (zsmulAddGroupHom (α := E.toAffine.Point) 2).ker

theorem index_formula (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    index2 E = 2 ^ Module.finrank ℤ E.toAffine.Point * torsion2 E := by
  haveI : Module.Finite ℤ E.toAffine.Point := mordell_weil_Q _
  exact FearlessRankCount.two_index_exact _

theorem torsion2_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] : 0 < torsion2 E := by
  haveI : Module.Finite ℤ E.toAffine.Point := mordell_weil_Q _
  let T := Submodule.torsion ℤ E.toAffine.Point
  haveI : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  let f : (zsmulAddGroupHom (α:=E.toAffine.Point) 2).ker → T := fun P =>
    ⟨P.1,(Submodule.mem_torsion_iff _).mpr ⟨⟨2,by norm_num⟩,P.2⟩⟩
  haveI : Finite (zsmulAddGroupHom (α:=E.toAffine.Point) 2).ker :=
    Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun x : T => x.val) h))
  unfold torsion2
  exact Nat.card_pos

theorem rank_from_index (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ)
    (h : index2 E = 2^r*torsion2 E) :
    Module.finrank ℤ E.toAffine.Point = r := by
  have hh := index_formula E
  rw [h] at hh
  have he : (2:ℕ)^Module.finrank ℤ E.toAffine.Point = 2^r :=
    Nat.eq_of_mul_eq_mul_right (torsion2_pos E) hh.symm
  exact Nat.pow_right_injective (by decide : 1<(2:ℕ)) he

theorem actual_continuation (E : WeierstrassCurve ℚ) (P : WeakFEPair ℂ)
    (h0 : P.f₀=0) (hg : P.g₀=0)
    (hm : ∀ s:ℂ,3/2<s.re → P.Λ s*Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ)) s=E.toAffine.LSeries s) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧ meromorphicOrderAt L 1=r := by
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hd : Differentiable ℂ P.Λ := fun s=>P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG := Gnorm_differentiable (Complex.log ((2*Real.pi:ℝ):ℂ))
  obtain ⟨r,hr⟩ := FearlessPrimeOrder.finite_order P h0 hg E G hm
  refine ⟨G*P.Λ,r,⟨fun s=>((hG.mul hd).analyticAt s),?_⟩,?_⟩
  · intro s hs
    simpa [G,Pi.mul_apply,mul_comm] using hm s hs
  · rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1)
      (Gnorm_one_ne_zero _),(hd.analyticAt 1).meromorphicOrderAt_eq,hr]
    rfl

#print axioms index_formula
#print axioms torsion2_pos
#print axioms rank_from_index
#print axioms actual_continuation
end FearlessUniversalRankAttack
