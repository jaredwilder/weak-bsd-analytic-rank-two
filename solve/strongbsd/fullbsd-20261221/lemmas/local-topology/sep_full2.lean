open scoped WeierstrassCurve.Projective in
/-- Addition is separately continuous in the lane's quotient topology: the bridge `intTop_eq_projTop` moves it to
the field-side topology, where right translation by `Q` is continuous as soon as some `R ≠ Q` has `Q + R ≠ Q - R`
(`continuous_add_right_of_aux`, two translations each used off its own diagonal); left translation is the same by
commutativity. -/
lemma sep_add_intTop_full {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (hR : haveI := hE; ∀ Q : (W.map (algebraMap R K)).Point, ∃ R' : (W.map (algebraMap R K)).Point,
      R' ≠ Q ∧ Q + R' ≠ Q - R') :
    haveI := hE; @SeparatelyContinuousAdd _ (intTop (K := K) W) _ := by
  haveI := hE
  rw [intTop_eq_projTop (K := K) (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R))
    hopen hemb W]
  letI : TopologicalSpace (W.map (algebraMap R K)).Point := projTop (W.map (algebraMap R K))
  refine ⟨fun {a} => ?_, fun {a} => continuous_add_right_of_aux _ a (hR a)⟩
  have hcomm : (fun x : (W.map (algebraMap R K)).Point => a + x) = (fun x => x + a) :=
    funext fun x => add_comm a x
  rw [hcomm]
  exact continuous_add_right_of_aux _ a (hR a)

open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index, every case: a finite point group has a finite quotient outright; an infinite one
always has a translation escape point (`hesc`), which gives separate continuity of addition for the lane topology. -/
lemma finite_E0_quotient_bad2 {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hesc : haveI := hE; Infinite (W.map (algebraMap R K)).Point →
      ∀ Q : (W.map (algebraMap R K)).Point, ∃ R' : (W.map (algebraMap R K)).Point,
        R' ≠ Q ∧ Q + R' ≠ Q - R')
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  rcases finite_or_infinite (W.map (algebraMap R K)).Point with hfin | hinf
  · exact Finite.of_surjective _ (QuotientAddGroup.mk_surjective (s := H))
  · exact finite_E0_quotient_bad W hE H (sep_add_intTop_full hopen hemb W hE (hesc hinf)) hpre

open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index, no side condition: the infinite case's escape point is `point_escape`
(`E = {Q} ∪ E[2]` would be finite, TauCeti's `finite_torsionBy`). -/
lemma finite_E0_quotient_bad3 {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  exact finite_E0_quotient_bad2 hopen hemb W hE H
    (fun hinf Q => by haveI := hinf; exact point_escape (W.map (algebraMap R K)) Q) hpre
