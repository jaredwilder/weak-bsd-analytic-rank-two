import FearlessE2605Descent
import FearlessRankCount
/-! Arithmetic rank lower bound for E_2605.
The thirty-two cosets are exhibited by literal rational points. -/
namespace FearlessE2605Rank
open FearlessE2605 FearlessE2605.E2605D WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def pt (x y : ℚ) (h : y^2=x^3-6786025*x) : E2605R.E.Point :=
  .some x y ((E2605R.E.equation_iff_nonsingular).mp (by
    rw [Affine.equation_iff]; simp [E2605R.E]; linear_combination h))

theorem pt_desc (x y : ℚ) (h : y^2=x^3-6786025*x) :
    δh (pt x y h) = (if x=0 then E2605D.sq (-6786025) else E2605D.sq x, if x=2605 then E2605D.sq 13572050 else E2605D.sq (x-2605)) := by
  rfl

theorem pt_desc_scaled (x y d e u v : ℚ) (h : y^2=x^3-6786025*x)
    (hx : x≠0) (hx' : x≠2605) (hd : d≠0) (he : e≠0) (hu : u≠0) (hv : v≠0)
    (h1 : x=d*u^2) (h2 : x-2605=e*v^2) :
    δh (pt x y h) = (E2605D.sq d,E2605D.sq e) := by
  rw [pt_desc,if_neg hx,if_neg hx']
  exact Prod.ext (by rw [h1,sq_scale _ _ hd hu]) (by rw [h2,sq_scale _ _ he hv])

noncomputable def points : Fin 32 → E2605R.E.Point :=
  ![0,
    pt (0) (0) (by norm_num),
    pt (2605) (0) (by norm_num),
    pt (-2605) (0) (by norm_num),
    pt (-1805) (79800) (by norm_num),
    pt (1357205/361) (1140052200/6859) (by norm_num),
    pt (-208400/441) (-515737900/9261) (by norm_num),
    pt (229761/16) (-108304959/64) (by norm_num),
    pt (99405) (31330200) (by norm_num),
    pt (-1357205/19881) (60314190200/2803221) (by norm_num),
    pt (5314721/1936) (-3865591281/85184) (by norm_num),
    pt (-25216400/10201) (-42100499100/1030301) (by norm_num),
    pt (-275560000/121801) (2611040643000/42508549) (by norm_num),
    pt (33061785241/11022400) (2980138260585789/36594368000) (by norm_num),
    pt (-21742166205/118570321) (-45431440100766000/1291112225369) (by norm_num),
    pt (308875686205/8346321) (-171236743252766000/24112521369) (by norm_num),
    pt (-18605/9) (1945900/27) (by norm_num),
    pt (12214845/3721) (25976903700/226981) (by norm_num),
    pt (-252164/841) (-1092821466/24389) (by norm_num),
    pt (10954025/484) (-36013434675/10648) (by norm_num),
    pt (66015625/13924) (-448158628125/1643032) (by norm_num),
    pt (-3779544484/2640625) (-353342471110686/4291015625) (by norm_num),
    pt (53291863045/5948721) (11770838777262500/14508930519) (by norm_num),
    pt (-15496418205/20457529) (6347352592912500/92529403667) (by norm_num),
    pt (-32631532164/13344409) (2164635773411034/48747126077) (by norm_num),
    pt (90555493084225/32631532164) (297051141752624908025/5894625233169288) (by norm_num),
    pt (-5550351797005/67393717609) (-413399786200295594700/17495611272449227) (by norm_num),
    pt (175560634371445/2130653281) (-2325003243071889279900/98348824797679) (by norm_num),
    pt (13917163132565045/1904976883681) (-1533901791740317489742700/2629266239648469329) (by norm_num),
    pt (-2585444151416271605/2783432626513009) (-10892498267981456623975902900/146849026017432077535223) (by norm_num),
    pt (4918143071741330025/895469835057604) (9602015005500158031353589075/26796399323137435252808) (by norm_num),
    pt (-466539784065011684/377592558291081) (591474653834916675749750686/7337280796239688602021) (by norm_num)]

@[reducible] def codes : Fin 32 → ℚ × ℚ := ![(1,1), (-1,-2605), (2605,2), (-2605,-5210), (-5,-10), (5,1042), (-521,-5), (521,521), (5,2), (-5,-5210), (521,1), (-521,-2605), (-1,-5), (1,521), (-2605,-10), (2605,1042), (-5,-2), (5,5210), (-521,-1), (521,2605), (1,5), (-1,-521), (2605,10), (-2605,-1042), (-1,-1), (1,2605), (-2605,-2), (2605,5210), (5,10), (-5,-1042), (521,5), (-521,-521)]

theorem code_nonzero : ∀ i : Fin 32, (codes i).1 ≠ 0 ∧ (codes i).2 ≠ 0 := by decide
theorem code_separate : ∀ i j : Fin 32, i ≠ j →
    ¬ IsSquare ((codes i).1 * (codes j).1) ∨ ¬ IsSquare ((codes i).2 * (codes j).2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [codes] at h <;> norm_num [codes] <;>
    first | contradiction | (left; decide) | (right; decide)

theorem points_desc : ∀ i : Fin 32, δh (points i) = (E2605D.sq (codes i).1,E2605D.sq (codes i).2) := by
  intro i
  fin_cases i
  · change δh 0 = (E2605D.sq 1,E2605D.sq 1)
    rw [map_zero,sq_one']; rfl
  · change δh (pt 0 0 (by norm_num)) = (E2605D.sq (-1),E2605D.sq (-2605))
    rw [pt_desc]; norm_num [sqm6786025]
  · change δh (pt 2605 0 (by norm_num)) = (E2605D.sq 2605,E2605D.sq 2)
    rw [pt_desc]; norm_num [sq13572050]
  · change δh (pt (-2605) (0) (by norm_num)) = (E2605D.sq (-2605),E2605D.sq (-5210))
    exact pt_desc_scaled _ _ _ _ (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-1805) (79800) (by norm_num)) = (E2605D.sq (-5),E2605D.sq (-10))
    exact pt_desc_scaled _ _ _ _ (19) (21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (1357205/361) (1140052200/6859) (by norm_num)) = (E2605D.sq (5),E2605D.sq (1042))
    exact pt_desc_scaled _ _ _ _ (521/19) (20/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-208400/441) (-515737900/9261) (by norm_num)) = (E2605D.sq (-521),E2605D.sq (-5))
    exact pt_desc_scaled _ _ _ _ (20/21) (521/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (229761/16) (-108304959/64) (by norm_num)) = (E2605D.sq (521),E2605D.sq (521))
    exact pt_desc_scaled _ _ _ _ (21/4) (19/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (99405) (31330200) (by norm_num)) = (E2605D.sq (5),E2605D.sq (2))
    exact pt_desc_scaled _ _ _ _ (141) (220) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-1357205/19881) (60314190200/2803221) (by norm_num)) = (E2605D.sq (-5),E2605D.sq (-5210))
    exact pt_desc_scaled _ _ _ _ (521/141) (101/141) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (5314721/1936) (-3865591281/85184) (by norm_num)) = (E2605D.sq (521),E2605D.sq (1))
    exact pt_desc_scaled _ _ _ _ (101/44) (521/44) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-25216400/10201) (-42100499100/1030301) (by norm_num)) = (E2605D.sq (-521),E2605D.sq (-2605))
    exact pt_desc_scaled _ _ _ _ (220/101) (141/101) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-275560000/121801) (2611040643000/42508549) (by norm_num)) = (E2605D.sq (-1),E2605D.sq (-5))
    exact pt_desc_scaled _ _ _ _ (16600/349) (10889/349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (33061785241/11022400) (2980138260585789/36594368000) (by norm_num)) = (E2605D.sq (1),E2605D.sq (521))
    exact pt_desc_scaled _ _ _ _ (181829/3320) (2889/3320) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-21742166205/118570321) (-45431440100766000/1291112225369) (by norm_num)) = (E2605D.sq (-2605),E2605D.sq (-10))
    exact pt_desc_scaled _ _ _ _ (2889/10889) (181829/10889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (308875686205/8346321) (-171236743252766000/24112521369) (by norm_num)) = (E2605D.sq (2605),E2605D.sq (1042))
    exact pt_desc_scaled _ _ _ _ (10889/2889) (16600/2889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-18605/9) (1945900/27) (by norm_num)) = (E2605D.sq (-5),E2605D.sq (-2))
    exact pt_desc_scaled _ _ _ _ (61/3) (145/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (12214845/3721) (25976903700/226981) (by norm_num)) = (E2605D.sq (5),E2605D.sq (5210))
    exact pt_desc_scaled _ _ _ _ (1563/61) (22/61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-252164/841) (-1092821466/24389) (by norm_num)) = (E2605D.sq (-521),E2605D.sq (-1))
    exact pt_desc_scaled _ _ _ _ (22/29) (1563/29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (10954025/484) (-36013434675/10648) (by norm_num)) = (E2605D.sq (521),E2605D.sq (2605))
    exact pt_desc_scaled _ _ _ _ (145/22) (61/22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (66015625/13924) (-448158628125/1643032) (by norm_num)) = (E2605D.sq (1),E2605D.sq (5))
    exact pt_desc_scaled _ _ _ _ (8125/118) (2439/118) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-3779544484/2640625) (-353342471110686/4291015625) (by norm_num)) = (E2605D.sq (-1),E2605D.sq (-521))
    exact pt_desc_scaled _ _ _ _ (61478/1625) (4523/1625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (53291863045/5948721) (11770838777262500/14508930519) (by norm_num)) = (E2605D.sq (2605),E2605D.sq (10))
    exact pt_desc_scaled _ _ _ _ (4523/2439) (61478/2439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-15496418205/20457529) (6347352592912500/92529403667) (by norm_num)) = (E2605D.sq (-2605),E2605D.sq (-1042))
    exact pt_desc_scaled _ _ _ _ (2439/4523) (8125/4523) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-32631532164/13344409) (2164635773411034/48747126077) (by norm_num)) = (E2605D.sq (-1),E2605D.sq (-1))
    exact pt_desc_scaled _ _ _ _ (180642/3653) (259603/3653) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (90555493084225/32631532164) (297051141752624908025/5894625233169288) (by norm_num)) = (E2605D.sq (1),E2605D.sq (2605))
    exact pt_desc_scaled _ _ _ _ (9516065/180642) (46159/180642) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-5550351797005/67393717609) (-413399786200295594700/17495611272449227) (by norm_num)) = (E2605D.sq (-2605),E2605D.sq (-2))
    exact pt_desc_scaled _ _ _ _ (46159/259603) (9516065/259603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (175560634371445/2130653281) (-2325003243071889279900/98348824797679) (by norm_num)) = (E2605D.sq (2605),E2605D.sq (5210))
    exact pt_desc_scaled _ _ _ _ (259603/46159) (180642/46159) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (13917163132565045/1904976883681) (-1533901791740317489742700/2629266239648469329) (by norm_num)) = (E2605D.sq (5),E2605D.sq (10))
    exact pt_desc_scaled _ _ _ _ (52758247/1380209) (29924402/1380209) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-2585444151416271605/2783432626513009) (-10892498267981456623975902900/146849026017432077535223) (by norm_num)) = (E2605D.sq (-5),E2605D.sq (-1042))
    exact pt_desc_scaled _ _ _ _ (719088889/52758247) (97158705/52758247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (4918143071741330025/895469835057604) (9602015005500158031353589075/26796399323137435252808) (by norm_num)) = (E2605D.sq (521),E2605D.sq (5))
    exact pt_desc_scaled _ _ _ _ (97158705/29924402) (719088889/29924402) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change δh (pt (-466539784065011684/377592558291081) (591474653834916675749750686/7337280796239688602021) (by norm_num)) = (E2605D.sq (-521),E2605D.sq (-521))
    exact pt_desc_scaled _ _ _ _ (29924402/19431741) (52758247/19431741) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem sq_eq_imp_square (a b : ℚ) (ha : a≠0) (hb : b≠0) (h : E2605D.sq a = E2605D.sq b) :
    IsSquare (a*b) := by
  have hz : E2605D.sq (a*b) = 0 := by rw [sq_mul _ _ ha hb,h,Q2_two]
  obtain ⟨r,hr,he⟩ := sq_zero_imp _ (mul_ne_zero ha hb) hz
  exact ⟨r,by simpa [pow_two] using he⟩

theorem desc_injective : Function.Injective (fun i : Fin 32 => δh (points i)) := by
  intro i j h
  by_contra hn
  change δh (points i) = δh (points j) at h
  rw [points_desc,points_desc] at h
  obtain ⟨hi1,hi2⟩ := code_nonzero i
  obtain ⟨hj1,hj2⟩ := code_nonzero j
  rcases code_separate i j hn with h1|h2
  · exact h1 (sq_eq_imp_square _ _ hi1 hj1 (congrArg Prod.fst h))
  · exact h2 (sq_eq_imp_square _ _ hi2 hj2 (congrArg Prod.snd h))

noncomputable def torsionSet : Finset E2605R.E.Point :=
  [0,pt 0 0 (by norm_num),pt 2605 0 (by norm_num),pt (-2605) 0 (by norm_num)].toFinset

theorem torsion_mem (x : (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker) : x.1 ∈ torsionSet := by
    rcases x with ⟨P,hP⟩
    rw [AddMonoidHom.mem_ker,zsmulAddGroupHom_apply,two_zsmul] at hP
    rcases P with _ | @⟨x,y,h⟩
    · change (0:E2605R.E.Point) ∈ torsionSet
      simp [torsionSet]
    · have hy : y = 0 := by
        by_contra hn
        have hne : y ≠ E2605R.E.negY x y := by
          simp [E2605R.E,Affine.negY]; intro he; apply hn; linarith
        rw [Point.add_self_of_Y_ne hne] at hP
        cases hP
      subst y
      rcases y0_tors x h with rfl|rfl|rfl <;> simp [torsionSet,pt]
theorem torsion_injective : Function.Injective (fun x : (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker =>
      (⟨x.1,torsion_mem x⟩ : torsionSet)) := fun a b h => Subtype.ext (congrArg (fun x : torsionSet => x.val) h)

theorem torsion_two_card_le :
    Nat.card (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker ≤ 4 := by
  have hc := Nat.card_le_card_of_injective _ torsion_injective
  rw [Nat.card_eq_finsetCard] at hc
  exact hc.trans (List.toFinset_card_le _ |>.trans (by simp [torsionSet]))


theorem quotient_card_lower :
    32 ≤ Nat.card (E2605R.E.Point ⧸ (zsmulAddGroupHom (α := E2605R.E.Point) 2).range) := by
  let A := E2605R.E.Point
  let H := (zsmulAddGroupHom (α := A) 2).range
  haveI : Module.Finite ℤ A := mordell_weil_Q _
  haveI : Finite (zsmulAddGroupHom (α := A) 2).ker := Finite.of_injective _ torsion_injective
  have hc : Nat.card (A ⧸ H) = 2 ^ Module.finrank ℤ A * Nat.card (zsmulAddGroupHom (α := A) 2).ker :=
    FearlessRankCount.two_index_exact A
  haveI : Finite (A ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.ne_of_gt (Nat.mul_pos (by positivity) Nat.card_pos))
  let f (i : Fin 32) : A ⧸ H := QuotientAddGroup.mk' H (points i)
  have hi : Function.Injective f := by
    intro i j h
    let d := QuotientAddGroup.lift H δh (by rw [δh_ker])
    exact desc_injective (congrArg d h)
  simpa using Nat.card_le_card_of_injective f hi

theorem rank_at_least_three : 3 ≤ Module.finrank ℤ E2605R.E.Point := by
  haveI : Module.Finite ℤ E2605R.E.Point := mordell_weil_Q _
  have h := quotient_card_lower
  rw [FearlessRankCount.two_index_exact] at h
  by_contra! hlt
  have hp : (2:ℕ)^Module.finrank ℤ E2605R.E.Point ≤ 4 := by
    interval_cases Module.finrank ℤ E2605R.E.Point <;> norm_num
  have hu := Nat.mul_le_mul hp torsion_two_card_le
  omega

#print axioms points_desc
#print axioms desc_injective
#print axioms quotient_card_lower
#print axioms rank_at_least_three
end FearlessE2605Rank
