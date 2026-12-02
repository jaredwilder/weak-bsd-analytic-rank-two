import PrimeDecomp
/-! Remove every higher prime power from the central residue.
The first two prime-power layers still carry the open arithmetic comparison. -/
namespace Campaign3Inverse
open Complex Filter
open scoped Topology

theorem real_right_to_complex_punctured :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun t : ℝ => (t:ℂ)) 1 := continuous_ofReal.continuousAt
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change (t:ℂ) ≠ 1
    exact ofReal_ne_one.mpr (ne_of_gt ht)

theorem real_right_to_complex_closed :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[{s : ℂ | 1 ≤ s.re}] (1:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun t : ℝ => (t:ℂ)) 1 := continuous_ofReal.continuousAt
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 1 ≤ (t:ℂ).re
    simpa using (le_of_lt (show 1 < t from ht))

noncomputable def ContinuedPrimeSquare (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  -logDeriv L z - HigherPart E z

theorem continued_prime_square_agrees
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : 3/2 < s.re) :
    ContinuedPrimeSquare E L s = PrimePart E s + SquarePart E s := by
  have he := continuation_mangoldt_identity E L hL s hs
  have he' := mangoldt_identity E s hs
  have hh := prime_decomposition E s hs
  unfold ContinuedPrimeSquare
  rw [← he,he',hh]
  ring

theorem continued_prime_square_residue
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (n : ℤ) (hn : meromorphicOrderAt L 1 = n) :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrimeSquare E L t)
      (𝓝[>] (1:ℝ)) (𝓝 (-(n:ℂ))) := by
  have hl := (Campaign2.log_residue_limit L n (hL.1 1) hn).comp real_right_to_complex_punctured
  have ht := (higher_zero_residue E).comp real_right_to_complex_closed
  have h := hl.neg.sub ht
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [] with t
  simp [Function.comp_def,ContinuedPrimeSquare]
  ring

theorem weakBSD_iff_prime_square
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
        Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrimeSquare E L t)
          (𝓝[>] (1:ℝ)) (𝓝 (-(Module.finrank ℤ E.Point:ℂ))) := by
  constructor
  · rintro ⟨L,hL,hr⟩
    refine ⟨L,hL,?_⟩
    have hh : meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point:ℤ):WithTop ℤ) := by
      exact_mod_cast hr
    simpa using continued_prime_square_residue E L hL (Module.finrank ℤ E.Point:ℤ) hh
  · rintro ⟨L,hL,hr⟩
    obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
    have hh := tendsto_nhds_unique (continued_prime_square_residue E L hL n hn) hr
    have he : n = (Module.finrank ℤ E.Point:ℤ) := by
      have hh' := neg_injective hh
      exact_mod_cast hh'
    refine ⟨L,hL,?_⟩
    rw [hn,he]
    rfl

#print axioms real_right_to_complex_punctured
#print axioms real_right_to_complex_closed
#print axioms continued_prime_square_agrees
#print axioms continued_prime_square_residue
#print axioms weakBSD_iff_prime_square
end Campaign3Inverse
