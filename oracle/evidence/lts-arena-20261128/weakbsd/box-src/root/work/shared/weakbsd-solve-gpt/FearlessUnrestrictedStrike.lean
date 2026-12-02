import FearlessUniversalRankAttack
open FearlessUniversalCuspBuild FearlessUniversalRankAttack
open Complex Filter Set MeasureTheory

theorem fearless_unrestricted_strike :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hmod : ∃ N : ℕ, 0 < N ∧ Transformation E N ∧ CuspLaw E N := by
    exact?
  obtain ⟨N,hN,ht,hc⟩ := hmod
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨P,h0,hg,hf,hm⟩ := pair_actual E N ht hc
  obtain ⟨L,r,hL,hr⟩ := actual_continuation E P h0 hg hm
  have hindex : index2 E = 2^r*torsion2 E := by
    apply le_antisymm
    · exact?
    · exact?
  have hRank := rank_from_index E r hindex
  exact ⟨L,hL.hasMeromorphicContinuation,by rw [hr,hRank]⟩

#print axioms fearless_unrestricted_strike
