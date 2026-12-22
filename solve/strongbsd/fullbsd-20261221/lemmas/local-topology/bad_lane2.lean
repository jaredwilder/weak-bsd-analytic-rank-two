open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index from the lane, with `E₀` given as the nonsingular-reduction subgroup: openness of
`E₀` in the quotient topology is openness of its preimage among primitive solutions (`isOpen_coinduced`). -/
lemma finite_E0_quotient_bad {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hsep : haveI := hE; @SeparatelyContinuousAdd _ (intTop (K := K) W) _)
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  have hopen : @IsOpen _ (intTop (K := K) W) (H : Set (W.map (algebraMap R K)).Point) :=
    isOpen_coinduced.mpr hpre
  exact @AddSubgroup.quotient_finite_of_isOpen _ _ (intTop (K := K) W) hsep
    (compactSpace_intTop (K := K) (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)) W) H hopen
