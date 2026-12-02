import TorsionCardinal
/-! Genuine finite residual module at all primes, with exact mod-three
rank from the orbit obstruction and explicit nonzero 3-torsion. -/
namespace GPT62Null
open GPT62Night FearlessGeometry CrossCloseKummerFp CrossCloseE2605 CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine Complex
set_option maxHeartbeats 20000000
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
noncomputable def closureToComplex : Geo →+ (EC 2605).toAffine.Point :=
  Point.map (W':=E) (IsAlgClosed.lift : K →ₐ[ℚ] ℂ)
theorem closureToComplex_injective : Function.Injective closureToComplex :=
  Point.map_injective (W':=E) _
noncomputable def torsionToComplex (p:ℕ) :
    torsion Geo p → torsion (EC 2605).toAffine.Point p :=
  fun P => ⟨closureToComplex P.val,by
    change p • closureToComplex P.val=0
    rw [← map_nsmul]
    exact (congrArg closureToComplex (show p • P.val=0 from P.property)).trans (map_zero _)⟩
theorem torsionToComplex_inj (p:ℕ) : Function.Injective (torsionToComplex p) := by
  intro P Q h
  exact Subtype.ext (closureToComplex_injective (congrArg Subtype.val h))
theorem actual_torsion_finite (p:ℕ) (hp:p≠0) : Finite (torsion Geo p) := by
  letI := complex_torsion_finite 2605 (by decide) p hp
  exact Finite.of_injective _ (torsionToComplex_inj p)
theorem actual_torsion_card_le (p:ℕ) (hp:p≠0) : Nat.card (torsion Geo p)≤p^2 := by
  letI := complex_torsion_finite 2605 (by decide) p hp
  exact (Nat.card_le_card_of_injective _ (torsionToComplex_inj p)).trans
    (complex_torsion_card_le 2605 (by decide) p hp)

theorem nonzero_three_torsion : ∃ P : torsion Geo 3,P≠0 := by
  let a : K := 2605
  have ha : a≠0 := by norm_num [a]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (n:=2) (by decide)
  have hr0 : r≠0 := by intro hh; simp [hh] at hr
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+2*a^2/r) (n:=2) (by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-a^2*x) (n:=2) (by decide)
  have hp : 3*(x^2-a^2)^2=4*a^4 := by
    rw [hx,show a^2+2*a^2/r-a^2=2*a^2/r by ring]
    field_simp [hr0]
    rw [hr]
    ring
  have hy0 : y≠0 := by
    intro hh
    rw [hh,zero_pow (by decide : (2:ℕ)≠0)] at hy
    have h := mul_eq_zero.mp (show x*(x^2-a^2)=0 by linear_combination -hy)
    rcases h with h|h
    · rw [h] at hp
      have hh : a^4=0 := by linear_combination -hp
      exact (pow_ne_zero _ ha) hh
    · rw [h] at hp
      simp [ha] at hp
  have hE : E.baseChange K = (short a).toAffine := by
    ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
      WeierstrassCurve.baseChange,short,a]
  have hP : (E.baseChange K).Nonsingular x y := by
    rw [hE]
    apply nonsing a ha (x,y)
    unfold eqn
    dsimp
    linear_combination hy
  have hneg : y≠(E.baseChange K).negY x y := by
    rw [hE]
    simp [short,negY]
    intro h
    exact hy0 (by linear_combination h/2)
  have hsl : (E.baseChange K).slope x x y y=(3*x^2-a^2)/(2*y) := by
    rw [slope_of_Y_ne rfl hneg,hE]
    simp [short,negY]
    ring_nf
  have hX : (E.baseChange K).addX x x ((E.baseChange K).slope x x y y)=x := by
    rw [hsl,hE]
    simp [short,addX]
    field_simp [hy0]
    linear_combination -hp-12*x*hy
  have hY : (E.baseChange K).addY x x y ((E.baseChange K).slope x x y y)
      = (E.baseChange K).negY x y := by
    unfold addY negAddY
    rw [hX,sub_self,mul_zero,zero_add]
  let P : Geo := .some x y hP
  have hd : P+P= -P := by
    unfold P
    rw [Point.add_self_of_Y_ne hneg,Point.neg_some,Point.some.injEq]
    exact ⟨hX,hY⟩
  have ht : 3 • P=0 := by rw [three_nsmul,hd,add_neg_cancel]
  refine ⟨⟨P,ht⟩,?_⟩
  intro h
  have hh : P=0 := congrArg Subtype.val h
  exact Point.some_ne_zero hP hh

theorem independent_orbit_pair (P:torsion Geo 3) (hn:P≠0) :
    ∃ g:G, LinearIndependent (ZMod 3) ![P,g • P] := by
  obtain ⟨g,hg⟩ := actual_three_orbit_escapes_span P hn
  refine ⟨g,LinearIndependent.pair_iff.mpr ?_⟩
  intro s t h
  have ht : t=0 := by
    by_contra ht
    apply hg
    apply Submodule.mem_span_singleton.mpr
    refine ⟨-(t⁻¹*s),?_⟩
    have hh : t • (g • P) = -(s • P) := eq_neg_of_add_eq_zero_right h
    have hhh := congrArg (fun q : torsion Geo 3 => t⁻¹ • q) hh
    simpa [smul_smul,ht,smul_neg,neg_smul] using hhh.symm
  subst t
  have hs : s • P=0 := by simpa using h
  exact ⟨(smul_eq_zero.mp hs).resolve_right hn,rfl⟩

theorem actual_three_torsion_card : Nat.card (torsion Geo 3)=9 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI := actual_torsion_finite 3 (by decide)
  letI := Fintype.ofFinite (torsion Geo 3)
  obtain ⟨P,hn⟩ := nonzero_three_torsion
  obtain ⟨g,hg⟩ := independent_orbit_pair P hn
  let f : ZMod 3 × ZMod 3 → torsion Geo 3 := fun q => q.1 • P+q.2 • (g • P)
  have hf : Function.Injective f := by
    intro q r he
    have hh : (q.1-r.1) • P+(q.2-r.2) • (g • P)=0 := by
      change q.1 • P+q.2 • (g • P)=r.1 • P+r.2 • (g • P) at he
      rw [sub_smul,sub_smul]
      rw [show (q.1 • P-r.1 • P)+(q.2 • (g • P)-r.2 • (g • P))=
        (q.1 • P+q.2 • (g • P))-(r.1 • P+r.2 • (g • P)) by abel,he,sub_self]
    have h := LinearIndependent.pair_iff.mp hg _ _ hh
    exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
  have hlo := Nat.card_le_card_of_injective f hf
  have hhi := actual_torsion_card_le 3 (by decide)
  have h9 : Nat.card (ZMod 3 × ZMod 3)=9 := by simp [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]
  rw [h9] at hlo
  omega

theorem actual_three_torsion_finrank : Module.finrank (ZMod 3) (torsion Geo 3)=2 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI := actual_torsion_finite 3 (by decide)
  letI := Fintype.ofFinite (torsion Geo 3)
  have h := Module.card_eq_pow_finrank (K:=ZMod 3) (V:=torsion Geo 3)
  rw [← Nat.card_eq_fintype_card,actual_three_torsion_card,ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 1<3) (show 3^(Module.finrank (ZMod 3) (torsion Geo 3))=3^2 by omega)
end
#print axioms actual_torsion_card_le
#print axioms nonzero_three_torsion
#print axioms independent_orbit_pair
#print axioms actual_three_torsion_card
#print axioms actual_three_torsion_finrank
end GPT62Null
