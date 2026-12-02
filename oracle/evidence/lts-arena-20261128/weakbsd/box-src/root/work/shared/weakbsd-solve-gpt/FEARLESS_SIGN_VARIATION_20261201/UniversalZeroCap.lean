import SignPartition
/-! An actual all-curves bound by the finite number of heat zeros,
not by an assumed arithmetic rank or a numerically guessed root count. -/
namespace FearlessSignVariation
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalMomentBound
open FearlessWallRoutes Complex MeasureTheory Set Filter
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def zeroCount (E:WeierstrassCurve ℚ) (c:ℝ) : ℕ :=
  Nat.card {t:ℝ // 1<t ∧ F E c t=0}

theorem certificate_exists (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    ∃ roots:Finset ℝ, roots.card≤zeroCount E c ∧ CrossingCertificate E c roots := by
  classical
  have hf : {t:ℝ | 1<t ∧ F E c t=0}.Finite :=
    (finite_zeros_half E c hc).subset (fun t ht=>⟨ht.1.le,ht.2⟩)
  let Z := hf.toFinset
  have hz (t:ℝ) : t∈Z ↔ 1<t ∧ F E c t=0 := hf.mem_toFinset
  have hcont : ContinuousOn (F E c) (Ioi 1) :=
    fun t ht=>(heat_real_analytic E c hc t (by have : 1<t := ht; linarith)).continuousAt.continuousWithinAt
  have htail : ∃ T:ℝ, ∀ t>T,0<F E c t := by
    refine ⟨max 1 (64/c),fun t ht=>?_⟩
    have ht0 : 0<t := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) ht)
    have hct : 64≤c*t := by
      have hh := (div_le_iff₀ hc).mp (le_of_lt ((le_max_right (1:ℝ) (64/c)).trans_lt ht))
      simpa [mul_comm] using hh
    exact (half_pos (Real.exp_pos _)).trans_le
      (FearlessExplicitUniversalBound.F_lower E c t hc ht0 hct)
  obtain ⟨S,hS,hcert⟩ := sign_partition (F E c) Z 1 le_rfl hcont hz htail
  let roots := S.image (fun t=>Real.log t^2)
  have hinj : Set.InjOn (fun t:ℝ=>Real.log t^2) S := by
    intro x hx y hy he
    have hx1 := ((hz x).mp (hS hx)).1
    have hy1 := ((hz y).mp (hS hy)).1
    rcases lt_trichotomy x y with hlt|heq|hgt
    · exact False.elim ((log_sq_strict hx1.le hlt).ne he)
    · exact heq
    · exact False.elim ((log_sq_strict hy1.le hgt).ne he.symm)
  refine ⟨roots,?_,?_⟩
  · have hcard : Z.card = zeroCount E c := by
      change hf.toFinset.card = Nat.card (↑{t:ℝ | 1<t ∧ F E c t=0} : Type)
      letI := hf.fintype
      rw [hf.card_toFinset, Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans ((Finset.card_le_card hS).trans_eq hcard)
  · intro t ht
    unfold roots
    rw [Finset.prod_image hinj]
    exact hcert t ht

theorem order_le_zero_count (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤p+2*zeroCount E c := by
  obtain ⟨roots,hcard,hcert⟩ := certificate_exists E c hc
  obtain ⟨L,r,hL,hr,hbound⟩ := crossing_cap E c hc ε h p hp roots hcert
  exact ⟨L,r,hL,hr,by omega⟩

theorem zero_count_bound_any_continuation (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p)
    (L:ℂ→ℂ) (hL:HasseWeil.HasMeromorphicContinuation E.toAffine L) :
    meromorphicOrderAt L 1 ≤ ((p+2*zeroCount E c:ℕ):WithTop ℤ) := by
  obtain ⟨K,r,hK,hr,hbound⟩ := order_le_zero_count E c hc ε h p hp
  have hh := meromorphicOrderAt_congr (hK.hasMeromorphicContinuation.unique hL 1)
  rw [hr] at hh
  rw [← hh]
  exact_mod_cast hbound

#print axioms certificate_exists
#print axioms order_le_zero_count
#print axioms zero_count_bound_any_continuation
end FearlessSignVariation
