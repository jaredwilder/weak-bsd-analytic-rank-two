import FearlessClose2605
namespace FearlessClose2605Upper
open FearlessE2605 FearlessE2605.E2605D FearlessE2605Rank FearlessClose2605 WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
local notation "sc" => E2605D.sq

theorem divisor_first (g : ℤ) (hg : g ∣ 6786025) :
    g.natAbs ∈ [1,5,25,521,2605,13025,271441,1357205,6786025] := by
  have hd : g.natAbs ∣ 5^2 * 521^2 := by
    have := Int.natAbs_dvd_natAbs.mpr hg
    norm_num at this ⊢
    exact this
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,hai⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp ha
  obtain ⟨j,hj,hbj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 521)).mp hb
  rw [← hab,hai,hbj]
  interval_cases i <;> interval_cases j <;> decide

theorem divisor_second (g : ℤ) (hg : g ∣ 13572050) :
    g.natAbs ∈ [1,5,25,521,2605,13025,271441,1357205,6786025,2,10,50,1042,5210,26050,542882,2714410,13572050] := by
  have hd : g.natAbs ∣ 2 * 6786025 := by
    have := Int.natAbs_dvd_natAbs.mpr hg
    norm_num at this ⊢
    exact this
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
  have h : a = 1 ∨ a=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp ha
  have hb' : (b:ℤ) ∣ 6786025 := by exact_mod_cast hb
  have hB := divisor_first (b:ℤ) hb'
  simp only [Int.natAbs_natCast] at hB
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases h with rfl|rfl <;> rcases hB with hB|hB|hB|hB|hB|hB|hB|hB|hB <;>
    rw [← hab,hB] <;> decide


theorem normalize_first (g : ℤ) (hg : g ∣ 6786025) :
    ∃ d : ℚ, d ∈ ([1,5,521,2605,-1,-5,-521,-2605] : List ℚ) ∧ sc (g:ℚ) = sc d ∧ ((0:ℤ)<g ↔ 0<d) := by
  have h := divisor_first g hg
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (1:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-1:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (5:ℚ) (5:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-5:ℚ) (-5:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (25:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-25:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (521:ℚ) (521:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-521:ℚ) (-521:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2605:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2605:ℚ) (2605:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2605:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2605:ℚ) (-2605:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (521:ℚ) (13025:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-521:ℚ) (-13025:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (271441:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-271441:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (5:ℚ) (1357205:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-5:ℚ) (-1357205:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (6786025:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-6786025:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)

theorem normalize_second (g : ℤ) (hg : g ∣ 13572050) :
    ∃ d : ℚ, d ∈ ([1,2,5,10,521,1042,2605,5210,-1,-2,-5,-10,-521,-1042,-2605,-5210] : List ℚ) ∧ sc (g:ℚ) = sc d ∧ ((0:ℤ)<g ↔ 0<d) := by
  have h := divisor_second g hg
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (1:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-1:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (5:ℚ) (5:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-5:ℚ) (-5:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (25:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-25:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (521:ℚ) (521:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-521:ℚ) (-521:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2605:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2605:ℚ) (2605:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2605:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2605:ℚ) (-2605:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (521:ℚ) (13025:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-521:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-521:ℚ) (-13025:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (271441:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-271441:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (5:ℚ) (1357205:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-5:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-5:ℚ) (-1357205:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1:ℚ) (6786025:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1:ℚ) (-6786025:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2:ℚ) (2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2:ℚ) (-2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(10:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (10:ℚ) (10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-10:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-10:ℚ) (-10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2:ℚ) (50:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2:ℚ) (-50:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1042:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1042:ℚ) (1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1042:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1042:ℚ) (-1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(5210:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (5210:ℚ) (5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-5210:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-5210:ℚ) (-5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(1042:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (1042:ℚ) (26050:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-1042:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-1042:ℚ) (-26050:ℚ) (5:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2:ℚ) (542882:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2:ℚ) (-542882:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(10:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (10:ℚ) (2714410:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-10:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-10:ℚ) (-2714410:ℚ) (521:ℚ) (by norm_num) (by norm_num) (by norm_num)
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> rw [h]
    · refine ⟨(2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (2:ℚ) (13572050:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨(-2:ℚ),by decide,?_,by norm_num⟩
      exact sq_eq_of (-2:ℚ) (-13572050:ℚ) (2605:ℚ) (by norm_num) (by norm_num) (by norm_num)

#print axioms normalize_first
#print axioms normalize_second

theorem ambient_cover (a b : ℚ)
    (ha : a ∈ ([1,5,521,2605,-1,-5,-521,-2605] : List ℚ))
    (hb : b ∈ ([1,2,5,10,521,1042,2605,5210,-1,-2,-5,-10,-521,-1042,-2605,-5210] : List ℚ))
    (hs : 0 < a ↔ 0 < b) :
    ∃ i : Fin 32, (sc a,sc b) = δh (points i) ∨
      (sc a,sc b) = δh (points i) + (sc 1,sc 2) := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha hb
  rcases ha with ha|ha|ha|ha|ha|ha|ha|ha
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      exact ⟨0,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨0,Or.inr ?_⟩
      rw [points_desc]
      change (sc (1:ℚ),sc (2:ℚ)) = (sc (1:ℚ),sc (1:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (1:ℚ) = sc (1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (2:ℚ) = sc (1:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (1:ℚ)*2 = 2 by norm_num]
        try exact (sq_eq_of (2:ℚ) (2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨20,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨20,Or.inr ?_⟩
      rw [points_desc]
      change (sc (1:ℚ),sc (10:ℚ)) = (sc (1:ℚ),sc (5:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (1:ℚ) = sc (1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (10:ℚ) = sc (5:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (5:ℚ)*2 = 10 by norm_num]
        try exact (sq_eq_of (10:ℚ) (10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨13,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨13,Or.inr ?_⟩
      rw [points_desc]
      change (sc (1:ℚ),sc (1042:ℚ)) = (sc (1:ℚ),sc (521:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (1:ℚ) = sc (1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (1042:ℚ) = sc (521:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (521:ℚ)*2 = 1042 by norm_num]
        try exact (sq_eq_of (1042:ℚ) (1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨25,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨25,Or.inr ?_⟩
      rw [points_desc]
      change (sc (1:ℚ),sc (5210:ℚ)) = (sc (1:ℚ),sc (2605:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (1:ℚ) = sc (1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (5210:ℚ) = sc (2605:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (2605:ℚ)*2 = 5210 by norm_num]
        try exact (sq_eq_of (5210:ℚ) (5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      refine ⟨8,Or.inr ?_⟩
      rw [points_desc]
      change (sc (5:ℚ),sc (1:ℚ)) = (sc (5:ℚ),sc (2:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (5:ℚ) = sc (5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (1:ℚ) = sc (2:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (2:ℚ)*2 = 4 by norm_num]
        try exact (sq_eq_of (1:ℚ) (4:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨8,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨28,Or.inr ?_⟩
      rw [points_desc]
      change (sc (5:ℚ),sc (5:ℚ)) = (sc (5:ℚ),sc (10:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (5:ℚ) = sc (5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (5:ℚ) = sc (10:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (10:ℚ)*2 = 20 by norm_num]
        try exact (sq_eq_of (5:ℚ) (20:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨28,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨5,Or.inr ?_⟩
      rw [points_desc]
      change (sc (5:ℚ),sc (521:ℚ)) = (sc (5:ℚ),sc (1042:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (5:ℚ) = sc (5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (521:ℚ) = sc (1042:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (1042:ℚ)*2 = 2084 by norm_num]
        try exact (sq_eq_of (521:ℚ) (2084:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨5,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨17,Or.inr ?_⟩
      rw [points_desc]
      change (sc (5:ℚ),sc (2605:ℚ)) = (sc (5:ℚ),sc (5210:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (5:ℚ) = sc (5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (2605:ℚ) = sc (5210:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (5210:ℚ)*2 = 10420 by norm_num]
        try exact (sq_eq_of (2605:ℚ) (10420:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨17,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      exact ⟨10,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨10,Or.inr ?_⟩
      rw [points_desc]
      change (sc (521:ℚ),sc (2:ℚ)) = (sc (521:ℚ),sc (1:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (521:ℚ) = sc (521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (2:ℚ) = sc (1:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (1:ℚ)*2 = 2 by norm_num]
        try exact (sq_eq_of (2:ℚ) (2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨30,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨30,Or.inr ?_⟩
      rw [points_desc]
      change (sc (521:ℚ),sc (10:ℚ)) = (sc (521:ℚ),sc (5:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (521:ℚ) = sc (521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (10:ℚ) = sc (5:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (5:ℚ)*2 = 10 by norm_num]
        try exact (sq_eq_of (10:ℚ) (10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨7,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨7,Or.inr ?_⟩
      rw [points_desc]
      change (sc (521:ℚ),sc (1042:ℚ)) = (sc (521:ℚ),sc (521:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (521:ℚ) = sc (521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (1042:ℚ) = sc (521:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (521:ℚ)*2 = 1042 by norm_num]
        try exact (sq_eq_of (1042:ℚ) (1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨19,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨19,Or.inr ?_⟩
      rw [points_desc]
      change (sc (521:ℚ),sc (5210:ℚ)) = (sc (521:ℚ),sc (2605:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (521:ℚ) = sc (521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (5210:ℚ) = sc (2605:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (2605:ℚ)*2 = 5210 by norm_num]
        try exact (sq_eq_of (5210:ℚ) (5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      refine ⟨2,Or.inr ?_⟩
      rw [points_desc]
      change (sc (2605:ℚ),sc (1:ℚ)) = (sc (2605:ℚ),sc (2:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (2605:ℚ) = sc (2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (1:ℚ) = sc (2:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (2:ℚ)*2 = 4 by norm_num]
        try exact (sq_eq_of (1:ℚ) (4:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨2,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨22,Or.inr ?_⟩
      rw [points_desc]
      change (sc (2605:ℚ),sc (5:ℚ)) = (sc (2605:ℚ),sc (10:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (2605:ℚ) = sc (2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (5:ℚ) = sc (10:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (10:ℚ)*2 = 20 by norm_num]
        try exact (sq_eq_of (5:ℚ) (20:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨22,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨15,Or.inr ?_⟩
      rw [points_desc]
      change (sc (2605:ℚ),sc (521:ℚ)) = (sc (2605:ℚ),sc (1042:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (2605:ℚ) = sc (2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (521:ℚ) = sc (1042:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (1042:ℚ)*2 = 2084 by norm_num]
        try exact (sq_eq_of (521:ℚ) (2084:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨15,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨27,Or.inr ?_⟩
      rw [points_desc]
      change (sc (2605:ℚ),sc (2605:ℚ)) = (sc (2605:ℚ),sc (5210:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (2605:ℚ) = sc (2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (2605:ℚ) = sc (5210:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (5210:ℚ)*2 = 10420 by norm_num]
        try exact (sq_eq_of (2605:ℚ) (10420:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨27,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      exact ⟨24,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨24,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-1:ℚ),sc (-2:ℚ)) = (sc (-1:ℚ),sc (-1:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-1:ℚ) = sc (-1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-2:ℚ) = sc (-1:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-1:ℚ)*2 = -2 by norm_num]
        try exact (sq_eq_of (-2:ℚ) (-2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨12,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨12,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-1:ℚ),sc (-10:ℚ)) = (sc (-1:ℚ),sc (-5:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-1:ℚ) = sc (-1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-10:ℚ) = sc (-5:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-5:ℚ)*2 = -10 by norm_num]
        try exact (sq_eq_of (-10:ℚ) (-10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨21,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨21,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-1:ℚ),sc (-1042:ℚ)) = (sc (-1:ℚ),sc (-521:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-1:ℚ) = sc (-1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-1042:ℚ) = sc (-521:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-521:ℚ)*2 = -1042 by norm_num]
        try exact (sq_eq_of (-1042:ℚ) (-1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨1,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨1,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-1:ℚ),sc (-5210:ℚ)) = (sc (-1:ℚ),sc (-2605:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-1:ℚ) = sc (-1:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-5210:ℚ) = sc (-2605:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-2605:ℚ)*2 = -5210 by norm_num]
        try exact (sq_eq_of (-5210:ℚ) (-5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      refine ⟨16,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-5:ℚ),sc (-1:ℚ)) = (sc (-5:ℚ),sc (-2:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-5:ℚ) = sc (-5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-1:ℚ) = sc (-2:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-2:ℚ)*2 = -4 by norm_num]
        try exact (sq_eq_of (-1:ℚ) (-4:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨16,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨4,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-5:ℚ),sc (-5:ℚ)) = (sc (-5:ℚ),sc (-10:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-5:ℚ) = sc (-5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-5:ℚ) = sc (-10:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-10:ℚ)*2 = -20 by norm_num]
        try exact (sq_eq_of (-5:ℚ) (-20:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨4,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨29,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-5:ℚ),sc (-521:ℚ)) = (sc (-5:ℚ),sc (-1042:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-5:ℚ) = sc (-5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-521:ℚ) = sc (-1042:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-1042:ℚ)*2 = -2084 by norm_num]
        try exact (sq_eq_of (-521:ℚ) (-2084:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨29,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨9,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-5:ℚ),sc (-2605:ℚ)) = (sc (-5:ℚ),sc (-5210:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-5:ℚ) = sc (-5:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-2605:ℚ) = sc (-5210:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-5210:ℚ)*2 = -10420 by norm_num]
        try exact (sq_eq_of (-2605:ℚ) (-10420:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨9,Or.inl (by rw [points_desc]; rfl)⟩
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      exact ⟨18,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨18,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-521:ℚ),sc (-2:ℚ)) = (sc (-521:ℚ),sc (-1:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-521:ℚ) = sc (-521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-2:ℚ) = sc (-1:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-1:ℚ)*2 = -2 by norm_num]
        try exact (sq_eq_of (-2:ℚ) (-2:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨6,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨6,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-521:ℚ),sc (-10:ℚ)) = (sc (-521:ℚ),sc (-5:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-521:ℚ) = sc (-521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-10:ℚ) = sc (-5:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-5:ℚ)*2 = -10 by norm_num]
        try exact (sq_eq_of (-10:ℚ) (-10:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨31,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨31,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-521:ℚ),sc (-1042:ℚ)) = (sc (-521:ℚ),sc (-521:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-521:ℚ) = sc (-521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-1042:ℚ) = sc (-521:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-521:ℚ)*2 = -1042 by norm_num]
        try exact (sq_eq_of (-1042:ℚ) (-1042:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨11,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨11,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-521:ℚ),sc (-5210:ℚ)) = (sc (-521:ℚ),sc (-2605:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-521:ℚ) = sc (-521:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-5210:ℚ) = sc (-2605:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-2605:ℚ)*2 = -5210 by norm_num]
        try exact (sq_eq_of (-5210:ℚ) (-5210:ℚ) (1:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
  · subst a
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      norm_num at hs
    · subst b
      refine ⟨26,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-2605:ℚ),sc (-1:ℚ)) = (sc (-2605:ℚ),sc (-2:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-2605:ℚ) = sc (-2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-1:ℚ) = sc (-2:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-2:ℚ)*2 = -4 by norm_num]
        try exact (sq_eq_of (-1:ℚ) (-4:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨26,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨14,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-2605:ℚ),sc (-5:ℚ)) = (sc (-2605:ℚ),sc (-10:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-2605:ℚ) = sc (-2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-5:ℚ) = sc (-10:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-10:ℚ)*2 = -20 by norm_num]
        try exact (sq_eq_of (-5:ℚ) (-20:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨14,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨23,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-2605:ℚ),sc (-521:ℚ)) = (sc (-2605:ℚ),sc (-1042:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-2605:ℚ) = sc (-2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-521:ℚ) = sc (-1042:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-1042:ℚ)*2 = -2084 by norm_num]
        try exact (sq_eq_of (-521:ℚ) (-2084:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨23,Or.inl (by rw [points_desc]; rfl)⟩
    · subst b
      refine ⟨3,Or.inr ?_⟩
      rw [points_desc]
      change (sc (-2605:ℚ),sc (-2605:ℚ)) = (sc (-2605:ℚ),sc (-5210:ℚ)) + (sc 1,sc 2)
      apply Prod.ext
      · change sc (-2605:ℚ) = sc (-2605:ℚ) + sc 1
        rw [sq_one',add_zero]
      · change sc (-2605:ℚ) = sc (-5210:ℚ) + sc 2
        rw [← sq_mul _ _ (by norm_num) (by norm_num), show (-5210:ℚ)*2 = -10420 by norm_num]
        try exact (sq_eq_of (-2605:ℚ) (-10420:ℚ) (2:ℚ) (by norm_num) (by norm_num) (by norm_num)).symm
    · subst b
      exact ⟨3,Or.inl (by rw [points_desc]; rfl)⟩

theorem image_generic (x y : ℚ) (he : y^2=x^3-6786025*x) (hy : y≠0) :
    ∃ i : Fin 32, (sc x,sc (x-2605)) = δh (points i) ∨
      (sc x,sc (x-2605)) = δh (points i) + (sc 1,sc 2) := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hxN : x ≠ 2605 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x*(x-2605)*(x+2605) := by nlinarith [sq_nonneg y]
  have hs : 0 < x ↔ 0 < x-2605 := by
    constructor
    · intro hx
      by_contra hc
      push_neg at hc
      have hh : x-2605 < 0 := lt_of_le_of_ne hc (sub_ne_zero.mpr hxN)
      have h1 := mul_neg_of_pos_of_neg hx hh
      have h2 := mul_neg_of_neg_of_pos h1 (show 0<x+2605 by linarith)
      linarith
    · intro h; linarith
  obtain ⟨g,hg,u,hu,hx⟩ := E2605Img.first_coord x y he hy
  obtain ⟨k,hk,v,hv,hx'⟩ := E2605Img.second_coord x y he hy
  obtain ⟨a,ha,haeq,hapos⟩ := normalize_first g hg
  obtain ⟨b,hb,hbeq,hbpos⟩ := normalize_second k hk
  have gne : (g:ℚ) ≠ 0 := by intro h; rw [h,zero_mul] at hx; exact hx0 hx
  have kne : (k:ℚ) ≠ 0 := by intro h; rw [h,zero_mul] at hx'; exact hxN (sub_eq_zero.mp hx')
  have hsign : 0<a ↔ 0<b := by
    rw [← hapos,← hbpos]
    have hu' : 0<u^2 := by positivity
    have hv' : 0<v^2 := by positivity
    have h1 : 0 < x ↔ 0 < g := by
      rw [hx,mul_pos_iff_of_pos_right hu']
      exact_mod_cast (Iff.rfl : 0 < g ↔ 0 < g)
    have h2 : 0 < x-2605 ↔ 0 < k := by
      rw [hx',mul_pos_iff_of_pos_right hv']
      exact_mod_cast (Iff.rfl : 0 < k ↔ 0 < k)
    exact h1.symm.trans (hs.trans h2)
  have h1 : sc x = sc a := by rw [hx,sq_scale _ _ gne hu,haeq]
  have h2 : sc (x-2605) = sc b := by rw [hx',sq_scale _ _ kne hv,hbeq]
  rw [h1,h2]
  exact ambient_cover a b ha hb hsign

theorem image_cover (P : E2605R.E.Point) :
    ∃ i : Fin 32, δh P = δh (points i) := by
  rcases P with _ | @⟨x,y,h⟩
  · exact ⟨0,rfl⟩
  by_cases hy : y=0
  · subst y
    rcases y0_tors x h with rfl|rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have hx : x≠0 := by rintro rfl; have := E2605R.eqn h; apply hy; nlinarith [sq_nonneg y]
  have hx' : x≠2605 := by rintro rfl; have := E2605R.eqn h; apply hy; nlinarith [sq_nonneg y]
  obtain ⟨i,hi|hi⟩ := image_generic x y (by have he := E2605R.eqn h; norm_num at he; exact he) hy
  · refine ⟨i,?_⟩
    change (if x=0 then sc (-6786025) else sc x,if x=2605 then sc 13572050 else sc (x-2605)) = _
    rw [if_neg hx,if_neg hx']; exact hi
  · exfalso
    apply bad_not_image (Point.some x y h - points i)
    rw [map_sub]
    change (if x=0 then sc (-6786025) else sc x,if x=2605 then sc 13572050 else sc (x-2605)) - δh (points i) = _
    rw [if_neg hx,if_neg hx',hi,add_sub_cancel_left]

theorem quotient_card_upper :
    Nat.card (E2605R.E.Point ⧸ (zsmulAddGroupHom (α := E2605R.E.Point) 2).range) ≤ 32 := by
  let f (i : Fin 32) : δh.range := ⟨δh (points i),⟨points i,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨z,P,rfl⟩
    obtain ⟨i,hi⟩ := image_cover P
    exact ⟨i,Subtype.ext hi.symm⟩
  have hh := Nat.card_le_card_of_surjective f hf
  rw [← AddSubgroup.index_ker δh,δh_ker] at hh
  simpa [AddSubgroup.index] using hh

theorem quotient_card_exact :
    Nat.card (E2605R.E.Point ⧸ (zsmulAddGroupHom (α := E2605R.E.Point) 2).range) = 32 :=
  le_antisymm quotient_card_upper quotient_card_lower

theorem torsion_card_ge :
    4 ≤ Nat.card (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker := by
  haveI : Finite (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker := Finite.of_injective _ torsion_injective
  let f (i : Fin 4) : (zsmulAddGroupHom (α := E2605R.E.Point) 2).ker :=
    ⟨points ⟨i.val,by omega⟩,by
      fin_cases i
      · change (2:ℤ) • (0:E2605R.E.Point) = 0
        exact zsmul_zero 2
      · change (2:ℤ) • pt 0 0 (by norm_num) = 0
        rw [two_zsmul]; exact Point.add_self_of_Y_eq (by simp [E2605R.E,Affine.negY])
      · change (2:ℤ) • pt 2605 0 (by norm_num) = 0
        rw [two_zsmul]; exact Point.add_self_of_Y_eq (by simp [E2605R.E,Affine.negY])
      · change (2:ℤ) • pt (-2605) 0 (by norm_num) = 0
        rw [two_zsmul]; exact Point.add_self_of_Y_eq (by simp [E2605R.E,Affine.negY])⟩
  have hf : Function.Injective f := by
    intro i j h
    have hh := congrArg Subtype.val h
    change points ⟨i.val,by omega⟩ = points ⟨j.val,by omega⟩ at hh
    exact Fin.ext (congrArg (fun z : Fin 32 => z.val) (desc_injective (congrArg δh hh)))
  simpa using Nat.card_le_card_of_injective f hf

theorem rank_three : Module.finrank ℤ E2605R.E.Point = 3 := by
  haveI : Module.Finite ℤ E2605R.E.Point := mordell_weil_Q _
  have hh := FearlessRankCount.two_index_exact E2605R.E.Point
  rw [quotient_card_exact,le_antisymm torsion_two_card_le torsion_card_ge] at hh
  have h : (2:ℕ)^Module.finrank ℤ E2605R.E.Point = 2^3 := by omega
  exact Nat.pow_right_injective (by norm_num : 1<(2:ℕ)) h

#print axioms ambient_cover
#print axioms image_cover
#print axioms quotient_card_exact
#print axioms rank_three
end FearlessClose2605Upper
