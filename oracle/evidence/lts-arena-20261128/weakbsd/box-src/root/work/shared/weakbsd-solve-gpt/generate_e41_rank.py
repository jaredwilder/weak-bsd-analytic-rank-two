from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
points = [None, ('0','0'),('41','0'),('-41','0'),('-9','120'),('841','24360'),('1681/9','67240/27'),('1025/16','25215/64'),('-656/25','20172/125'),('-64/25','8184/125'),('42025/64','8598315/512'),('18081/400','1023729/8000'),('-16400/441','974980/9261'),('-1681/841','1412040/24389'),('44649/961','4437840/29791'),('-39401/1089','4168880/35937')]
def fmt(x):return '('+str(x)+')'
def root(z):
 for d in [1,2,41,82,-1,-2,-41,-82]:
  t=z/d
  if t>0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator:return d,Q(isqrt(t.numerator),isqrt(t.denominator))
 raise ValueError(z)
codes=[(1,1),(-1,-41),(41,2)]
for a,b in points[3:]:
 x,y=Q(a),Q(b);assert y*y==x**3-1681*x
 codes.append((root(x)[0],root(x-41)[0]))
assert len(set(codes))==16
s='''import FearlessE41Descent
import FearlessRankCount
/-! Full arithmetic rank-two certificate for E_41, adapted from the Claude E29 descent.
The sixteen cosets are exhibited by literal rational points. -/
namespace FearlessE41Rank
open FearlessE41 FearlessE41.E41D WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def pt (x y : ℚ) (h : y^2=x^3-1681*x) : E41R.E.Point :=
  .some x y ((E41R.E.equation_iff_nonsingular).mp (by
    rw [Affine.equation_iff]; simp [E41R.E]; linear_combination h))

theorem pt_desc (x y : ℚ) (h : y^2=x^3-1681*x) :
    δh (pt x y h) = (if x=0 then sq (-1681) else sq x, if x=41 then sq 3362 else sq (x-41)) := by
  rfl

theorem pt_desc_scaled (x y d e u v : ℚ) (h : y^2=x^3-1681*x)
    (hx : x≠0) (hx' : x≠41) (hd : d≠0) (he : e≠0) (hu : u≠0) (hv : v≠0)
    (h1 : x=d*u^2) (h2 : x-41=e*v^2) :
    δh (pt x y h) = (sq d,sq e) := by
  rw [pt_desc,if_neg hx,if_neg hx']
  exact Prod.ext (by rw [h1,sq_scale _ _ hd hu]) (by rw [h2,sq_scale _ _ he hv])

noncomputable def points : Fin 16 → E41R.E.Point :=
  ![0,
'''
s+=',\n'.join('    pt '+fmt(a)+' '+fmt(b)+' (by norm_num)' for a,b in points[1:])+']\n'
s+='\ndef codes : Fin 16 → ℚ × ℚ := !['+', '.join('('+str(a)+','+str(b)+')' for a,b in codes)+']\n'
s+='''
theorem code_nonzero : ∀ i : Fin 16, (codes i).1 ≠ 0 ∧ (codes i).2 ≠ 0 := by decide
theorem code_separate : ∀ i j : Fin 16, i ≠ j →
    ¬ IsSquare ((codes i).1 * (codes j).1) ∨ ¬ IsSquare ((codes i).2 * (codes j).2) := by decide

theorem points_desc : ∀ i : Fin 16, δh (points i) = (sq (codes i).1,sq (codes i).2) := by
  intro i
  fin_cases i
  · change δh 0 = (sq 1,sq 1)
    rw [map_zero,sq_one']; rfl
  · change δh (pt 0 0 _) = (sq (-1),sq (-41))
    rw [pt_desc]; norm_num [sqm1681]
  · change δh (pt 41 0 _) = (sq 41,sq 2)
    rw [pt_desc]; norm_num [sq3362]
'''
for (a,b),(d,e) in zip(points[3:],codes[3:]):
 x=Q(a);_,u=root(x);_,v=root(x-41)
 s+=f'  · change δh (pt {fmt(a)} {fmt(b)} _) = (sq {fmt(d)},sq {fmt(e)})\n'
 s+=f'    exact pt_desc_scaled _ _ _ _ {fmt(u)} {fmt(v)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n'
s+='''
theorem sq_eq_imp_square (a b : ℚ) (ha : a≠0) (hb : b≠0) (h : sq a = sq b) :
    IsSquare (a*b) := by
  have hz : sq (a*b) = 0 := by rw [sq_mul _ _ ha hb,h,Q2_two]
  obtain ⟨r,hr,he⟩ := sq_zero_imp _ (mul_ne_zero ha hb) hz
  exact ⟨r,by simpa [pow_two] using he⟩

theorem desc_injective : Function.Injective (fun i : Fin 16 => δh (points i)) := by
  intro i j h
  by_contra hn
  rw [points_desc,points_desc] at h
  obtain ⟨hi1,hi2⟩ := code_nonzero i
  obtain ⟨hj1,hj2⟩ := code_nonzero j
  rcases code_separate i j hn with h1|h2
  · exact h1 (sq_eq_imp_square _ _ hi1 hj1 (congrArg Prod.fst h))
  · exact h2 (sq_eq_imp_square _ _ hi2 hj2 (congrArg Prod.snd h))

theorem quotient_card_lower :
    16 ≤ Nat.card (E41R.E.Point ⧸ (zsmulAddGroupHom (α := E41R.E.Point) 2).range) := by
  haveI : Finite δh.range := Finite.of_injective
    (fun x : δh.range => (⟨x.1,by obtain ⟨P,hP⟩ := x.property; rw [← hP]; exact δh_img P⟩ : S)) (fun a b h => Subtype.ext (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective
    (fun i : Fin 16 => (⟨δh (points i),⟨points i,rfl⟩⟩ : δh.range))
    (fun i j h => desc_injective (congrArg Subtype.val h))
  rw [← AddSubgroup.index_ker δh,δh_ker] at h
  simpa [AddSubgroup.index] using h

theorem quotient_card_exact :
    Nat.card (E41R.E.Point ⧸ (zsmulAddGroupHom (α := E41R.E.Point) 2).range) = 16 :=
  le_antisymm E41_descent_bound16_E quotient_card_lower

noncomputable def torsionSet : Finset E41R.E.Point :=
  [0,pt 0 0 (by norm_num),pt 41 0 (by norm_num),pt (-41) 0 (by norm_num)].toFinset

theorem torsion_two_card_le :
    Nat.card (zsmulAddGroupHom (α := E41R.E.Point) 2).ker ≤ 4 := by
  have hm (x : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker) : x.1 ∈ torsionSet := by
    rcases x with ⟨P,hP⟩
    rw [AddMonoidHom.mem_ker,zsmulAddGroupHom_apply,two_zsmul] at hP
    rcases P with _ | @⟨x,y,h⟩
    · simp [torsionSet]
    · have hy : y = 0 := by
        by_contra hn
        have hne : y ≠ E41R.E.negY x y := by
          simp [E41R.E,Affine.negY]; intro he; apply hn; linarith
        rw [Point.add_self_of_Y_ne hne] at hP
        cases hP
      subst y
      rcases y0_tors x h with rfl|rfl|rfl <;> simp [torsionSet,pt]
  have hi : Function.Injective (fun x : (zsmulAddGroupHom (α := E41R.E.Point) 2).ker =>
      (⟨x.1,hm x⟩ : torsionSet)) := fun a b h => Subtype.ext (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_finsetCard] at hc
  exact hc.trans (List.toFinset_card_le _ |>.trans (by simp [torsionSet]))

theorem rank_two : Module.finrank ℤ E41R.E.Point = 2 := by
  haveI : Module.Finite ℤ E41R.E.Point := mordell_weil_Q _
  have he := FearlessRankCount.two_index_exact E41R.E.Point
  rw [quotient_card_exact] at he
  have hk := torsion_two_card_le
  have hge : 2 ≤ Module.finrank ℤ E41R.E.Point := by
    by_contra! h
    have hh : 2 ^ Module.finrank ℤ E41R.E.Point ≤ 2 := by
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  obtain ⟨T,hc,ht⟩ := En_two_torsion (⟨0,0,0,-1681,0⟩ : WeierstrassCurve ℚ) 41 (by norm_num) (by norm_num)
  have hh := B1.two_pow_finrank_mul_card_le E41R.E.Point T ht
  rw [hc,quotient_card_exact] at hh
  have hle : Module.finrank ℤ E41R.E.Point ≤ 2 := by
    by_contra! hn
    have hp : 8 ≤ 2 ^ Module.finrank ℤ E41R.E.Point := Nat.pow_le_pow_right (by norm_num) hn
    omega
  omega

#print axioms points_desc
#print axioms desc_injective
#print axioms quotient_card_lower
#print axioms quotient_card_exact
#print axioms torsion_two_card_le
#print axioms rank_two
end FearlessE41Rank
'''
Path('/root/work/shared/weakbsd-solve-gpt/FearlessE41Rank.lean').write_text(s)
