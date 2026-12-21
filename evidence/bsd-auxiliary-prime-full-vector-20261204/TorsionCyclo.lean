import ResidualFrob
import CycloFrob
import E2605InertLocal
import ActualE2605ConjugationNonscalar
namespace BSDCyclo
open GPT62Morning CrossCloseCM3 CrossCloseThree CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped NumberField Pointwise Topology
noncomputable section
set_option maxHeartbeats 2500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem coordinates_agree (g:GQ71)
    (hg:∀ t:VQ71,g • t=complexConj71 • t)
    (x y:L71) (h:(CrossCloseThree.E (2605:L71)).Nonsingular x y)
    (h3:3 • (Point.some x y h:(CrossCloseThree.E (2605:L71)).Point)=0) :
    g x=complexConj71 x ∧ g y=complexConj71 y := by
  let P:AQ71 := actual2605PointEquiv (Point.some x y h)
  have hP : P = Point.some x y (E2605_geo_three_curve_eq ▸ h) :=
    actual2605PointEquiv_some x y h
  have h3P : 3 • P = 0 := by
    rw [←map_nsmul]
    exact (congrArg actual2605PointEquiv h3).trans (map_zero actual2605PointEquiv)
  let t:VQ71 := ⟨P,h3P⟩
  have hh := congrArg Subtype.val (hg t)
  change g • P = complexConj71 • P at hh
  rw [hP] at hh
  simp only [galois_smul_eq,Point.map_some,Point.some.injEq] at hh
  exact hh

theorem conj_negative_square (z:L71) (m : ℕ) (hm : 0 < m) (hz : z^2 = -(m : L71)) :
    complexConj71 z= -z := by
  have hs : (complexConj71 z)^2= -(m:L71) := by
    rw [← map_pow,hz,map_neg,map_natCast]
  have hmul:(complexConj71 z-z)*(complexConj71 z+z)=0 := by
    calc
      _ = (complexConj71 z)^2-z^2 := by ring
      _ = 0 := by rw [hs,hz,sub_self]
  rcases mul_eq_zero.mp hmul with h|h
  · have hfix := sub_eq_zero.mp h
    have hc : star (embedding71 z)=embedding71 z := by rw [←conj_embedding,hfix]
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp (by simpa only [Complex.star_def] using hc)
    have he : (embedding71 z)^2= -(m:ℂ) := by
      rw [←map_pow,hz,map_neg,map_natCast]
    rw [hr] at he
    have he' : r^2= -(m:ℝ) := by exact_mod_cast he
    have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
    exfalso
    nlinarith [sq_nonneg r]
  · exact eq_neg_of_add_eq_zero_left h

theorem torsion_controls_i (g:GQ71) (hg:∀ t:VQ71,g • t=complexConj71 • t) :
    ∃ i:L71, i^2= -1 ∧ g i= -i := by
  obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:L71) (by decide:0<2)
  obtain ⟨P,Q,x,x',hP0,hQ0,hP,hQ,h3P,h3Q,hprod⟩ :=
    two_branch_threetorsion_points (2605:L71) (by norm_num)
  obtain ⟨y,h,he⟩:=hP
  subst P
  have hy : y≠0 := by
    intro hy
    have hh:y=(CrossCloseThree.E (2605:L71)).negY x y := by simp [CrossCloseThree.E,Affine.negY,hy]
    rw [three_nsmul,Point.add_self_of_Y_eq hh,add_zero] at h3P
    exact hP0 h3P
  have hxpoly : 3*(x^2-(2605:L71)^2)^2=4*(2605:L71)^4 := by
    have hc := CrossCloseArithmetic.three_torsion_poly ((2605:L71)^2) x y
      (by exact h)
      (by exact h3P) (by norm_num)
    unfold CrossCloseOdd.psi at hc
    linear_combination hc
  have heq:y^2=x^3-(2605:L71)^2*x := by
    simpa [CrossCloseThree.E,Affine.equation_iff,sub_eq_add_neg] using h.1
  have hi0 : i≠0 := by intro h; rw [h] at hi; norm_num at hi
  have hnew : (CrossCloseThree.E (2605:L71)).Nonsingular (-x) (i*y) := by
    apply (Affine.nonsingular_iff' _ _).mpr
    constructor
    · rw [Affine.equation_iff]
      dsimp [CrossCloseThree.E]
      simp only [zero_mul,add_zero,zero_add]
      rw [mul_pow,hi]
      linear_combination -heq
    · right
      dsimp [CrossCloseThree.E]
      simpa only [zero_mul,add_zero] using mul_ne_zero (by norm_num : (2:L71)≠0) (mul_ne_zero hi0 hy)
  have h3new := three_torsion_from_exact_division_poly (2605:L71) (-x) (i*y) hnew
    (mul_ne_zero hi0 hy) (by simpa only [neg_sq] using hxpoly)
  have h1 := (coordinates_agree g hg x y h h3P).2
  have h2 := (coordinates_agree g hg (-x) (i*y) hnew h3new).2
  rw [map_mul,map_mul,h1] at h2
  have hcy : complexConj71 y ≠ 0 := by simpa using complexConj71.injective.ne hy
  have hei := mul_right_cancel₀ hcy h2
  refine ⟨i,hi,hei.trans ?_⟩
  exact conj_negative_square i 1 (by decide) (by simpa using hi)

theorem torsion_controls_zeta3 (g:GQ71) (hg:∀ t:VQ71,g • t=complexConj71 • t) :
    ∃ z:L71, z^2+z+1=0 ∧ g z=z^2 := by
  obtain ⟨P,Q,x,x',hP0,hQ0,hP,hQ,h3P,h3Q,hprod⟩ :=
    two_branch_threetorsion_points (2605:L71) (by norm_num)
  obtain ⟨y,h,hPe⟩:=hP
  obtain ⟨y',h',hQe⟩:=hQ
  subst P; subst Q
  have hx := (coordinates_agree g hg x y h h3P).1
  have hx' := (coordinates_agree g hg x' y' h' h3Q).1
  let u:L71 := 3*x*x'/(2605:L71)^2
  have hu : u^2= -3 := by
    dsimp [u]
    norm_num at hprod ⊢
    linear_combination (3 / (6786025:L71)^2)*hprod
  have hgu : g u=complexConj71 u := by simp only [u,map_div₀,map_mul,map_pow,map_ofNat,hx,hx']
  have hneg : g u= -u := hgu.trans (conj_negative_square u 3 (by decide) (by simpa using hu))
  let z:L71 := (u-1)/2
  have hz : z^2+z+1=0 := by
    dsimp [z]
    linear_combination hu/4
  refine ⟨z,hz,?_⟩
  dsimp [z]
  rw [map_div₀,map_sub,map_one,map_ofNat,hneg]
  linear_combination -hu/4

theorem actual_torsion_frob_mod12 (g:GQ71) (hg:∀ t:VQ71,g • t=complexConj71 • t)
    (p:ℕ) [Fact p.Prime] (hp:3<p) (I:Ideal (𝓞 L71)) [I.IsPrime]
    (hu:I.under ℤ=Ideal.span {(p:ℤ)}) (hf:IsArithFrobAt ℤ g I) :
    p%12=11 := by
  obtain ⟨i,hi,hgi⟩ := torsion_controls_i g hg
  obtain ⟨z,hz,hgz⟩ := torsion_controls_zeta3 g hg
  have h4:=frob_root4 p hp I hu g hf i hi hgi
  have h3:=frob_root3 p hp I hu g hf z hz hgz
  omega

#print axioms coordinates_agree
#print axioms conj_negative_square
#print axioms torsion_controls_i
#print axioms torsion_controls_zeta3
#print axioms actual_torsion_frob_mod12
end
end BSDCyclo
