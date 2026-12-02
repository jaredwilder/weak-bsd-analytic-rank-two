import FearlessUniversalFrickeControls
open FearlessUniversalCloseV3 FearlessUniversalRankAttack
open FearlessUniversalCuspBuild FearlessUniversalFricke
open Complex Filter Set MeasureTheory
set_option maxHeartbeats 30000

theorem fearless_full_slash_v3 :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hm : ∃ N : ℕ, 0 < N ∧ Transformation E N := by
    exact?
  obtain ⟨N,hN,ht⟩ := hm
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L,r,hL,hr⟩ := continuation_of_slash E N ht
  have hidx : index2 E = 2^r*torsion2 E := by
    apply le_antisymm
    · exact?
    · exact?
  exact ⟨L,hL.hasMeromorphicContinuation,by rw [hr,rank_from_index E r hidx]⟩

#print axioms fearless_full_slash_v3

theorem fearless_full_fricke_v3 :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hf : ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε := by
    exact?
  obtain ⟨c,ε,hc,he,hf⟩ := hf
  obtain ⟨L,r,hL,hr,hp,hvan,hne⟩ := fricke_finite_jets E c hc ε he hf
  apply (fricke_moments_iff_index E c hc ε he hf).mpr
  refine ⟨r,hvan,hne,?_⟩
  apply le_antisymm
  · exact?
  · exact?

#print axioms fearless_full_fricke_v3
