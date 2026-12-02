import FormalConjectures.Millennium.BSD
open WeierstrassCurve

/-! Close shot 1 (/solve step 1): fire the whole weakBSD at the kernel and let it name what is missing. -/

theorem close1 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E _
  refine ⟨_, ?cont, ?ord⟩
  all_goals sorry

/-- Loophole probe: a continuation is pinned to the true L-series on Re s > 3/2 (no free choice of L). -/
theorem pinned (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (h : HasseWeil.HasMeromorphicContinuation E L) :
    ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s :=
  h.2
