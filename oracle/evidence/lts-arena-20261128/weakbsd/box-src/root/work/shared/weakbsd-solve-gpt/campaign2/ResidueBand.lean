import HalfplanePatch
/-! An integer-valued residue is certified by a strict-gap enclosure on
any nontrivial approach filter. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem integer_band_unique (a b : ℤ)
    (h : |(a : ℝ) - (b : ℝ)| ≤ 1/2) : a = b := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hh : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith
  · have hh : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith

theorem residue_band_order (M : ℂ → ℂ) (n r : ℤ) (l : Filter ℂ) [l.NeBot]
    (hl : l ≤ 𝓝[≠] (1:ℂ)) (hM : MeromorphicAt M 1)
    (hn : meromorphicOrderAt M 1 = n)
    (hb : ∀ᶠ z in l, |((z-1)*logDeriv M z).re - (r:ℝ)| ≤ 1/2) :
    n = r := by
  have hlim := (log_residue_limit M n hM hn).mono_left hl
  have hre : Tendsto (fun z : ℂ ↦ ((z-1)*logDeriv M z).re) l (𝓝 (n:ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp hlim)
  have hdist : Tendsto (fun z : ℂ ↦ |((z-1)*logDeriv M z).re - (r:ℝ)|) l
      (𝓝 |(n:ℝ)-(r:ℝ)|) := (hre.sub tendsto_const_nhds).abs
  exact integer_band_unique n r (le_of_tendsto hdist hb)

theorem weakBSD_iff_sparse_residue_band
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ (L : ℂ → ℂ) (l : Filter ℂ), l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
        HasseWeil.HasMeromorphicContinuation E L ∧
        ∀ᶠ z in l, |((z-1)*logDeriv L z).re - (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2 := by
  constructor
  · intro h
    obtain ⟨L,hL,hlim⟩ := (weakBSD_iff_log_residue E).mp h
    refine ⟨L,𝓝[≠] 1,inferInstance,le_rfl,hL,?_⟩
    have hre : Tendsto (fun z : ℂ ↦ ((z-1)*logDeriv L z).re) (𝓝[≠] 1)
        (𝓝 (Module.finrank ℤ E.Point:ℝ)) := by
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hlim
    have hdist : Tendsto (fun z : ℂ ↦ |((z-1)*logDeriv L z).re -
        (Module.finrank ℤ E.Point:ℝ)|) (𝓝[≠] 1) (𝓝 0) := by
      simpa using (hre.sub (tendsto_const_nhds (x := (Module.finrank ℤ E.Point:ℝ)))).abs
    exact hdist.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))
  · rintro ⟨L,l,hl0,hl,hL,hb⟩
    letI := hl0
    obtain ⟨n,hn⟩ := finite_meromorphic_order_all E L hL
    have he := residue_band_order L n (Module.finrank ℤ E.Point : ℤ) l hl (hL.1 1) hn (by exact_mod_cast hb)
    refine ⟨L,hL,?_⟩
    rw [hn,he]
    rfl

#print axioms integer_band_unique
#print axioms residue_band_order
#print axioms weakBSD_iff_sparse_residue_band
end Campaign2
