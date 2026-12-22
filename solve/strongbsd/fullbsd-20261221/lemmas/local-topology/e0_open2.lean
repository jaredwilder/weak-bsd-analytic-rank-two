open scoped WeierstrassCurve.Projective in
/-- `E₀` is open in the lane's quotient topology: a primitive solution lies over `E₀` exactly when
its own reduction is nonsingular (scaling by a unit of `R` preserves nonsingularity), and that
condition depends only on the coordinates modulo the open maximal ideal. -/
lemma preimage_E0_open {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic) :
    haveI := hE; IsOpen (toPtR (K := K) W ⁻¹'
      {P | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
        (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)}) := by
  haveI := hE
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  -- a nonsingular reduction has a unit coordinate
  have unit_of_ns : ∀ q : Fin 3 → R,
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·) →
      ∃ i, IsUnit (q i) := by
    intro q hns
    by_contra hcon
    push_neg at hcon
    have h0 : (fun i => IsLocalRing.residue R (q i)) = 0 := by
      funext i
      exact (IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i)))
    rw [h0] at hns
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hns
  have key : ∀ p : SR W, (∃ q : Fin 3 → R,
      (toPtR (K := K) W p).point = ⟦(algebraMap R K <| q ·)⟧ ∧
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)) ↔
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·) := by
    intro p
    constructor
    · rintro ⟨q, hq, hns⟩
      obtain ⟨i, hi⟩ := unit_of_ns q hns
      obtain ⟨j, hj⟩ := p.2.1
      have hpq : (fun k => algebraMap R K (p.1 k)) ≈ (fun k => algebraMap R K (q k)) :=
        Quotient.exact hq
      obtain ⟨u, hu⟩ := hpq
      have hu' : ∀ k, (u : K) * algebraMap R K (q k) = algebraMap R K (p.1 k) := fun k =>
        congrFun hu k
      set c : R := p.1 i * ↑hi.unit⁻¹ with hc
      have huc : (u : K) = algebraMap R K c := by
        have h1 := hu' i
        have hqi : algebraMap R K (q i) ≠ 0 := by
          intro h
          exact (hi.map (algebraMap R K)).ne_zero h
        rw [hc, map_mul, ← h1, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
      have hpc : ∀ k, p.1 k = c * q k := by
        intro k
        apply hinj
        rw [map_mul, ← huc, hu' k]
      have hcu : IsUnit c := by
        have : IsUnit (c * q j) := by rw [← hpc j]; exact hj
        exact isUnit_of_mul_isUnit_left this
      have hres : (fun k => IsLocalRing.residue R (p.1 k)) =
          IsLocalRing.residue R c • (fun k => IsLocalRing.residue R (q k)) := by
        funext k
        rw [hpc k, map_mul]
        rfl
      rw [hres]
      exact (WeierstrassCurve.Projective.nonsingular_smul _ (hcu.map _)).mpr hns
    · intro hns
      exact ⟨p.1, rfl, hns⟩
  have hm : IsOpen ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) :=
    IsLocalRing.isOpen_maximalIdeal R
  have hset : IsOpen {p : SR W |
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·)} := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    refine ⟨{p' : SR W | ∀ k, p'.1 k - p.1 k ∈ IsLocalRing.maximalIdeal R}, ?_, ?_, ?_⟩
    · intro p' hp'
      have hrr : (fun k => IsLocalRing.residue R (p'.1 k)) =
          (fun k => IsLocalRing.residue R (p.1 k)) := by
        funext k
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        exact hp' k
      show (W.map (IsLocalRing.residue R)).Nonsingular (fun k => IsLocalRing.residue R (p'.1 k))
      rw [hrr]
      exact hp
    · have hEq : {p' : SR W | ∀ k, p'.1 k - p.1 k ∈ IsLocalRing.maximalIdeal R} =
          ⋂ k, (fun p' : SR W => p'.1 k - p.1 k) ⁻¹'
            ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) := by
        ext p'
        simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun k =>
        hm.preimage (((continuous_apply k).comp continuous_subtype_val).sub continuous_const)
    · intro k
      simp
  have hpre : toPtR (K := K) W ⁻¹'
      {P | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
        (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)} =
      {p : SR W | (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·)} :=
    Set.ext key
  rw [hpre]
  exact hset
