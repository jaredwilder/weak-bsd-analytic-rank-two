
/-! ### Section 2: DVR topology helpers (using only compactness + finite residue field) -/

section DVR
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- Principal ideal `π^m R` as a set. -/
def piPow (π : R) (m : ℕ) : Set R := {x | ∃ y, x = π ^ m * y}

lemma piPow_eq_range (π : R) (m : ℕ) : piPow π m = Set.range fun y : R => π ^ m * y := by
  ext x; simp [piPow, eq_comm]

lemma piPow_mem_iff {π : R} (m : ℕ) (x : R) :
    x ∈ piPow π m ↔ x ∈ Ideal.span ({π ^ m} : Set R) := by
  simp only [piPow, Set.mem_setOf_eq, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

lemma isClosed_piPow (π : R) (m : ℕ) : IsClosed (piPow π m) := by
  rw [piPow_eq_range]; exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

lemma exists_finset_coset_reps {π : R} (hπ : Irreducible π) :
    ∀ m : ℕ, ∃ F : Finset R, ∀ x : R, ∃ r ∈ F, x - r ∈ piPow π m := by
  intro m
  induction m with
  | zero =>
    exact ⟨{0}, fun x => ⟨0, Finset.mem_singleton_self 0, ⟨x, by simp⟩⟩⟩
  | succ m ih =>
    obtain ⟨F, hF⟩ := ih
    letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    let R0 : Finset R := Finset.univ.image (Function.surjInv IsLocalRing.residue_surjective)
    have hR0 : ∀ y : R, ∃ s ∈ R0, y - s ∈ piPow π 1 := by
      intro y
      let s := Function.surjInv IsLocalRing.residue_surjective (IsLocalRing.residue R y)
      refine ⟨s, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
      exact (IsLocalRing.residue_eq_zero_iff (y - s)).mp (by
        simp [map_sub, s, Function.surjInv_eq IsLocalRing.residue_surjective])
    refine ⟨F.biUnion fun r => R0.image fun s => r + π ^ m * s, fun x => ?_⟩
    obtain ⟨r, hr, y, hy⟩ := hF x
    obtain ⟨s, hs, z, hz⟩ := hR0 y
    refine ⟨r + π ^ m * s,
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ hs⟩, ⟨z, ?_⟩⟩
    calc x - (r + π ^ m * s) = (x - r) - π ^ m * s := by ring
      _ = π ^ m * (y - s) := by rw [hy]; ring
      _ = π ^ m * (π ^ 1 * z) := by rw [hz]
      _ = π ^ (m + 1) * z := by rw [pow_succ]; ring

lemma isOpen_coset_piPow (π : R) (m : ℕ) (a : R) (hO : IsOpen (piPow π m)) :
    IsOpen ((a + ·) '' piPow π m) := by
  have : (a + ·) '' piPow π m = (fun x => x - a) ⁻¹' piPow π m := by
    ext x; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
    · rintro ⟨y, hy⟩; exact ⟨π ^ m * y, ⟨y, rfl⟩, by linear_combination -hy⟩
  rw [this]
  exact hO.preimage (continuous_id.sub continuous_const)

lemma isOpen_piPow {π : R} (hπ : Irreducible π) (m : ℕ) : IsOpen (piPow π m) := by
  obtain ⟨F, hF⟩ := exists_finset_coset_reps hπ m
  have hcompl : (piPow π m)ᶜ =
      ⋃ r ∈ F.filter (fun r => r ∉ piPow π m), (fun y : R => r + π ^ m * y) '' Set.univ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Set.mem_image,
      Set.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨r, hr, y, hy⟩ := hF x
      refine ⟨r, ⟨hr, ?_⟩, y, by linear_combination -hy⟩
      intro hrp; apply hx
      obtain ⟨w, hw⟩ := hrp
      exact ⟨w + y, by linear_combination hy + hw⟩
    · rintro ⟨r, ⟨_, hrp⟩, y, rfl⟩ hx
      apply hrp
      obtain ⟨w, hw⟩ := hx
      exact ⟨w - y, by linear_combination hw⟩
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun r _ =>
    (isCompact_univ.image (continuous_const.add (continuous_const.mul continuous_id))).isClosed

lemma isUnit_iff_not_mem_piPow_one {π : R} (hπ : Irreducible π) (x : R) :
    IsUnit x ↔ x ∉ piPow π 1 := by
  rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
  exact IsLocalRing.notMem_maximalIdeal.symm

lemma isClosed_isUnit {π : R} (hπ : Irreducible π) : IsClosed {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isOpen_piPow hπ 1).isClosed_compl

lemma isOpen_isUnit {π : R} (hπ : Irreducible π) : IsOpen {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isClosed_piPow π 1).isOpen_compl

lemma continuous_residue {π : R} (hπ : Irreducible π) :
    @Continuous R (IsLocalRing.ResidueField R) _ ⊥ (IsLocalRing.residue R) := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro c
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
  have : IsLocalRing.residue R ⁻¹' {IsLocalRing.residue R r} =
      (r + ·) '' piPow π 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, piPow]
    rw [show IsLocalRing.residue R x = IsLocalRing.residue R r ↔
        IsLocalRing.residue R (x - r) = 0 by simp [map_sub, sub_eq_zero]]
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton,
        dvd_iff_exists_eq_mul_right]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨π * y, ⟨y, by ring⟩, by linear_combination -hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
  rw [this]
  exact isOpen_coset_piPow π 1 r (isOpen_piPow hπ 1)

/-- Dividing a continuous map `f : X → R` taking values in `π^m R` by `π^m` is continuous. -/
lemma continuous_div_piPow {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (m : ℕ) {f g : X → R} (hf : Continuous f) (hfg : ∀ x, f x = π ^ m * g x) :
    Continuous g := by
  let φ : R → piPow π m := fun y => ⟨π ^ m * y, ⟨y, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩
  have hcont : Continuous φ := (continuous_const.mul continuous_id).subtype_mk _
  let e : R ≃ₜ piPow π m :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hcont)
  have hg : g = e.symm ∘ fun x => ⟨f x, ⟨g x, hfg x⟩⟩ := by
    ext x
    exact hbij.1 (show φ (g x) = φ (e.symm ⟨f x, ⟨g x, hfg x⟩⟩) by
      rw [show φ (e.symm _) = e (e.symm _) from rfl, e.apply_symm_apply]
      exact Subtype.ext (hfg x).symm)
  rw [hg]
  exact e.symm.continuous.comp (hf.subtype_mk _)

/-- Local primitive rescaling lemma: near `x₀` where `F x₀ ≠ 0`, `F x = π^m • g x`
    with `g` continuous and primitive (some coordinate a unit). -/
lemma exists_open_nhd_primitive {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (F : X → Fin 3 → R) (hF : Continuous F) (x₀ : X) (hne : F x₀ ≠ 0) :
    ∃ (U : Set X) (hU : IsOpen U) (_ : x₀ ∈ U) (m : ℕ) (g : X → Fin 3 → R),
      ContinuousOn g U ∧
      (∀ x ∈ U, ∀ i, F x i = π ^ m * g x i) ∧
      (∀ x ∈ U, ∃ i, IsUnit (g x i)) := by
  have hval : ∀ i, F x₀ i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), F x₀ i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  have hex : ∃ i, F x₀ i ≠ 0 := by by_contra h; push_neg at h; exact hne (funext h)
  let I : Finset (Fin 3) := Finset.univ.filter fun i => F x₀ i ≠ 0
  have hI : I.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : F x₀ i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv0 : ∀ i, F x₀ i ∈ piPow π m := by
    intro i
    by_cases hi : F x₀ i = 0
    · exact ⟨0, by simp [hi]⟩
    · have hle : m ≤ deg i := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      refine ⟨(u : R) * π ^ (deg i - m), ?_⟩
      rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hle]
  have hndiv0 : F x₀ i₀ ∉ piPow π (m + 1) := by
    have hi₀ : F x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    rintro ⟨y, hy⟩
    have : (u : R) = π * y := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [show π ^ m * (u : R) = F x₀ i₀ by rw [hu, mul_comm, hdeg0], hy, pow_succ, mul_assoc]
    exact (isUnit_iff_not_mem_piPow_one hπ (u : R)).mp u.isUnit ⟨y, by rw [pow_one]; exact this⟩
  let U : Set X := ⋂ i : Fin 3, (fun x => F x i) ⁻¹' ((F x₀ i + ·) '' piPow π (m + 1))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_coset_piPow π (m + 1) (F x₀ i) (isOpen_piPow hπ (m + 1))).preimage
      ((continuous_apply i).comp hF)
  have hx₀U : x₀ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact ⟨0, ⟨0, by simp⟩, by simp⟩
  have hmemU : ∀ x ∈ U, ∀ i, F x i ∈ piPow π m := by
    intro x hx i
    have hxi : F x i - F x₀ i ∈ piPow π (m + 1) := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i
      dsimp only at hy
      exact ⟨y, by linear_combination -hy⟩
    obtain ⟨a, ha⟩ := hdiv0 i
    obtain ⟨b, hb⟩ := hxi
    exact ⟨a + π * b, by rw [pow_succ] at hb; linear_combination ha + hb⟩
  -- Choose `g` via divisibility on `U` (and `0` outside `U`).
  let g : X → Fin 3 → R := fun x i =>
    if hx : x ∈ U then (hmemU x hx i).choose else 0
  have hfg : ∀ x ∈ U, ∀ i, F x i = π ^ m * g x i := fun x hx i => by
    simp only [g, dif_pos hx]
    exact (hmemU x hx i).choose_spec
  have hgU : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_pi fun i => ?_
    exact continuous_div_piPow hπ m
      (((continuous_apply i).comp hF).comp continuous_subtype_val)
      (fun x => hfg x.1 x.2 i)
  have hprim : ∀ x ∈ U, ∃ i, IsUnit (g x i) := fun x hx => by
    refine ⟨i₀, (isUnit_iff_not_mem_piPow_one hπ _).mpr ?_⟩
    rintro ⟨z, hz⟩
    apply hndiv0
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i₀
    refine ⟨z - y, ?_⟩
    have h1 := hfg x hx i₀
    rw [hz] at h1
    dsimp only at hy
    linear_combination h1 + hy
  exact ⟨U, hU, hx₀U, m, g, hgU, hfg, hprim⟩

/-- Scaling any nonzero vector in `K³` into a primitive vector in `R³`. -/
lemma exists_primitive_rep {π : R} (hπ : Irreducible π) (p : Fin 3 → K) (hp : p ≠ 0) :
    ∃ (c : Kˣ) (q : Fin 3 → R),
      (∃ i, IsUnit (q i)) ∧ ∀ i, algebraMap R K (q i) = c * p i := by
  have hfrac : ∀ i, ∃ a b : R, b ≠ 0 ∧ p i = algebraMap R K a / algebraMap R K b := fun i => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (p i)
    refine ⟨a, b, nonZeroDivisors.ne_zero b.2, ?_⟩
    have hb : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero b.2)
    field_simp [hb]; exact hab
  let B : R := ∏ i : Fin 3, (hfrac i).choose_spec.choose
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hfrac i).choose_spec.choose_spec.1
  have hBK : algebraMap R K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hB
  have hint : ∀ i, ∃ r : R, algebraMap R K r = algebraMap R K B * p i := fun i => by
    obtain ⟨hb0, hpi⟩ := (hfrac i).choose_spec.choose_spec
    obtain ⟨d, hd⟩ : (hfrac i).choose_spec.choose ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hb : algebraMap R K (hfrac i).choose_spec.choose ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    have hpb : p i * algebraMap R K (hfrac i).choose_spec.choose = algebraMap R K (hfrac i).choose := by
      rw [eq_div_iff hb] at hpi; exact hpi
    refine ⟨(hfrac i).choose * d, ?_⟩
    rw [map_mul, hd, map_mul]
    linear_combination (-(algebraMap R K d)) * hpb
  let r : Fin 3 → R := fun i => (hint i).choose
  have hr : r ≠ 0 := by
    intro h0; apply hp; ext i
    have := (hint i).choose_spec
    have h0i : (hint i).choose = 0 := congrFun h0 i
    rw [h0i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hBK
  -- Pull out minimum π-adic exponent of `r`.
  have hval : ∀ i, r i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), r i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  let I : Finset (Fin 3) := Finset.univ.filter fun i => r i ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by by_contra h; push_neg at h; exact hr (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : r i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv : ∀ i, ∃ q : R, r i = π ^ m * q := fun i => by
    by_cases hi : r i = 0
    · exact ⟨0, by simp [hi]⟩
    · obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      have hle := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      exact ⟨(u : R) * π ^ (deg i - m), by
        rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hle]⟩
  let q : Fin 3 → R := fun i => (hdiv i).choose
  have hπK : algebraMap R K (π ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
  refine ⟨Units.mk0 (algebraMap R K B / algebraMap R K (π ^ m)) (div_ne_zero hBK hπK), q, ?_, ?_⟩
  · refine ⟨i₀, ?_⟩
    have hi₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    have hq0 : q i₀ = u := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [← (hdiv i₀).choose_spec, hu, mul_comm, hdeg0]
    rw [hq0]; exact u.isUnit
  · intro i
    simp only [Units.val_mk0]
    field_simp [hπK]
    have h1 := (hint i).choose_spec
    have hri : (hint i).choose = π ^ m * q i := (hdiv i).choose_spec
    rw [hri, map_mul] at h1
    linear_combination h1

end DVR

/-! ### Section 3: Projective curve topology (both `S_K` and `S_𝒪`) -/

-- copied from the parent RS55a L2090 (kernel-accepted there)
section TopCurve
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- A nonsingular projective solution is not the zero vector (every partial vanishes at 0). -/
lemma ne_zero_of_nonsingular {k : Type*} [Field k] {W : WeierstrassCurve.Projective k} {p : Fin 3 → k}
    (h : W.Nonsingular p) : p ≠ 0 := by
  rintro rfl
  rw [WeierstrassCurve.Projective.nonsingular_iff] at h
  simp at h

/-- For an elliptic Weierstrass curve over a field, every nonzero solution is nonsingular. -/
lemma nonsingular_of_wPoly_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    [W.IsElliptic] {p : Fin 3 → k} (hp : p ≠ 0) (heq : wPoly W p = 0) :
    W.Nonsingular p := by
  -- Bridges `wPoly` to Mathlib's `Projective.Nonsingular` for elliptic curves (12-21: replaces the invented
  -- `polynomial_ne_zero_of_isElliptic`): split on Z; Z = 0 forces X = 0, Y ≠ 0; Z ≠ 0 is the affine statement.
  have hE : W.Equation p := by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using heq
  by_cases hz : p 2 = 0
  · have hx : p 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero hE hz
    have hy : p 1 ≠ 0 := by
      intro hy; apply hp; ext i; fin_cases i <;> simp [hx, hy, hz]
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    exact ⟨hE, Or.inr (by simp [hx, hy])⟩
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp hE)

/-- Nonzero solutions of `W` over `K`. -/
abbrev SK (W : WeierstrassCurve.Projective K) := {p : Fin 3 → K // p ≠ 0 ∧ wPoly W p = 0}

/-- Primitive solutions of `W₀` over `R`. -/
abbrev SR (W₀ : WeierstrassCurve.Projective R) :=
  {p : Fin 3 → R // (∃ i, IsUnit (p i)) ∧ wPoly W₀ p = 0}

def toPtK (W : WeierstrassCurve.Projective K) [W.IsElliptic] (p : SK W) : W.Point :=
  { point := ⟦p.1⟧, nonsingular := nonsingular_of_wPoly_zero W p.2.1 p.2.2 }

def toPtR (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (p : SR W₀) : (W₀.map (algebraMap R K)).Point :=
  toPtK (W₀.map (algebraMap R K))
    ⟨fun i => algebraMap R K (p.1 i),
     by
       obtain ⟨i, hi⟩ := p.2.1
       intro h0
       have := congrFun h0 i
       exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero this,
     by rw [wPoly_map, p.2.2, map_zero]⟩

/-- Quotient topology on `W.Point` induced from `SK W`. -/
def projTop (W : WeierstrassCurve.Projective K) [W.IsElliptic] : TopologicalSpace W.Point :=
  TopologicalSpace.coinduced (toPtK W) inferInstance

/-- Quotient topology on `(W₀.map ι).Point` induced from `SR W₀`. -/
def intTop (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    TopologicalSpace (W₀.map (algebraMap R K)).Point :=
  TopologicalSpace.coinduced (toPtR (K := K) W₀) inferInstance

lemma toPtR_surjective {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    Function.Surjective (toPtR (K := K) W₀) := by
  intro P
  obtain ⟨p, hp⟩ := Quotient.exists_rep P.point
  have hns : (W₀.map (algebraMap R K)).Nonsingular p := by
    have := P.nonsingular; rw [← hp] at this; exact this
  have hp0 : p ≠ 0 := by
    intro h0; exact (ne_zero_of_nonsingular hns) h0
  have hpW : wPoly (W₀.map (algebraMap R K)) p = 0 := by
    simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1
  obtain ⟨c, q, hprim, hq⟩ := exists_primitive_rep hπ p hp0
  have hqW : wPoly W₀ q = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, ← wPoly_map, show (fun i => algebraMap R K (q i)) = fun i => (c : K) * p i
        from funext hq, wPoly_smul, hpW, mul_zero]
  refine ⟨⟨q, hprim, hqW⟩, ?_⟩
  apply WeierstrassCurve.Projective.Point.ext
  change ⟦fun i => algebraMap R K (q i)⟧ = P.point
  rw [← hp]; apply Quotient.sound
  exact ⟨c, funext fun i => (hq i).symm⟩

lemma toPtR_eq_iff (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (s₁ s₂ : SR W₀) :
    toPtR (K := K) W₀ s₁ = toPtR (K := K) W₀ s₂ ↔
      ∃ u : Rˣ, ∀ i, s₂.1 i = (u : R) * s₁.1 i := by
  constructor
  · intro h
    have hpt : (⟦fun i => algebraMap R K (s₁.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
        ⟦fun i => algebraMap R K (s₂.1 i)⟧ := congrArg WeierstrassCurve.Projective.Point.point h
    obtain ⟨c, hc⟩ := Quotient.exact hpt.symm
    obtain ⟨i₁, hi₁⟩ := s₁.2.1
    obtain ⟨i₂, hi₂⟩ := s₂.2.1
    let a : R := s₂.1 i₁ * (hi₁.unit⁻¹ : Rˣ)
    let b : R := s₁.1 i₂ * (hi₂.unit⁻¹ : Rˣ)
    have h1 : algebraMap R K a = c := by
      have hc1 : (c : K) * algebraMap R K (s₁.1 i₁) = algebraMap R K (s₂.1 i₁) :=
        congrFun hc i₁
      have hne1 : algebraMap R K (s₁.1 i₁) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₁.unit).ne_zero
      change algebraMap R K (s₂.1 i₁ * ↑hi₁.unit⁻¹) = c
      rw [map_mul, ← hc1]
      field_simp [hne1]
      simp [map_units_inv]
      exact mul_inv_cancel₀ hne1
    have h2 : algebraMap R K b = (c : K)⁻¹ := by
      have hc2 : (c : K) * algebraMap R K (s₁.1 i₂) = algebraMap R K (s₂.1 i₂) :=
        congrFun hc i₂
      have hne2 : algebraMap R K (s₂.1 i₂) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₂.unit).ne_zero
      change algebraMap R K (s₁.1 i₂ * ↑hi₂.unit⁻¹) = (c : K)⁻¹
      have hu2 : algebraMap R K (↑hi₂.unit⁻¹ : R) = (algebraMap R K (s₂.1 i₂))⁻¹ := by
        simp [map_units_inv]
      have hne1' : algebraMap R K (s₁.1 i₂) ≠ 0 := by
        intro h0; apply hne2; rw [← hc2, h0, mul_zero]
      rw [map_mul, hu2, ← hc2]
      field_simp [c.ne_zero, hne1']
    have hab : a * b = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_one, h1, h2, mul_inv_cancel₀ c.ne_zero]
    let u : Rˣ := ⟨a, b, hab, by rw [mul_comm, hab]⟩
    refine ⟨u, fun i => ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul]; change algebraMap R K (s₂.1 i) = algebraMap R K a * algebraMap R K (s₁.1 i)
    rw [h1]; exact (congrFun hc i).symm
  · rintro ⟨u, hu⟩
    apply WeierstrassCurve.Projective.Point.ext
    symm
    apply Quotient.sound
    refine ⟨Units.map (algebraMap R K).toMonoidHom u, funext fun i => ?_⟩
    simp [hu i, map_mul, Units.smul_def]

lemma compactSpace_SR {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R) :
    CompactSpace (SR W₀) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsClosed {p : Fin 3 → R | ∃ i, IsUnit (p i)} := by
    have : {p : Fin 3 → R | ∃ i, IsUnit (p i)} =
        ⋃ i : Fin 3, (fun p : Fin 3 → R => p i) ⁻¹' {x : R | IsUnit x} := by ext p; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => (isClosed_isUnit hπ).preimage (continuous_apply i)
  have h2 : IsClosed {p : Fin 3 → R | wPoly W₀ p = 0} :=
    isClosed_eq (by unfold wPoly; fun_prop) continuous_const
  exact (h1.inter h2).isCompact

lemma isClosedMap_toPtR {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsClosedMap (SR W₀) (W₀.map (algebraMap R K)).Point _ (intTop (K := K) W₀)
      (toPtR (K := K) W₀) := by
  letI := intTop (K := K) W₀
  intro C hC
  refine isClosed_coinduced.mpr ?_
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  let Uset : Set R := {x : R | IsUnit x}
  have hUcomp : IsCompact Uset := (isClosed_isUnit hπ).isCompact
  let act : R × (Fin 3 → R) → Fin 3 → R := fun p i => p.1 * p.2 i
  have hact_cont : Continuous act :=
    continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  have hpre : Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C)) =
      act '' (Uset ×ˢ (Subtype.val '' C)) := by
    ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Uset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s₂, ⟨s₁, hs₁C, heq⟩, rfl⟩
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s₁ s₂).mp heq
      exact ⟨((u : R), s₁.1), ⟨u.isUnit, s₁, hs₁C, rfl⟩, funext fun i => (hu i).symm⟩
    · rintro ⟨⟨a, p₁⟩, ⟨ha, s₁, hs₁C, rfl⟩, rfl⟩
      let u : Rˣ := ha.unit
      have hprim : ∃ i, IsUnit (act (a, s₁.1) i) :=
        let ⟨i, hi⟩ := s₁.2.1; ⟨i, ha.mul hi⟩
      have heqW : wPoly W₀ (act (a, s₁.1)) = 0 := by
        change wPoly W₀ (fun i => a * s₁.1 i) = 0; rw [wPoly_smul, s₁.2.2, mul_zero]
      refine ⟨⟨act (a, s₁.1), hprim, heqW⟩, ⟨s₁, hs₁C, ?_⟩, rfl⟩
      exact (toPtR_eq_iff (K := K) W₀ s₁ ⟨act (a, s₁.1), hprim, heqW⟩).mpr
        ⟨u, fun i => rfl⟩
  have hcl : IsClosed (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [hpre]
    exact (hUcomp.prod (hC.isCompact.image continuous_subtype_val)).image hact_cont |>.isClosed
  have : toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C) =
      Subtype.val ⁻¹' (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  rw [this]
  exact hcl.preimage continuous_subtype_val

lemma compactSpace_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @CompactSpace (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  refine ⟨by
    rw [← (toPtR_surjective (K := K) hπ W₀).range_eq]
    exact isCompact_range continuous_coinduced_rng⟩

lemma t2Space_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @T2Space (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  have hcl := isClosedMap_toPtR (K := K) hπ W₀
  have hq : Continuous (toPtR (K := K) W₀) := continuous_coinduced_rng
  refine ⟨fun x y hxy => ?_⟩
  -- Prove `{x}` is closed using `hcl` on `{s}`:
  have hxs : IsClosed ({x} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ x
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hys : IsClosed ({y} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ y
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hdisj : Disjoint (toPtR (K := K) W₀ ⁻¹' {x}) (toPtR (K := K) W₀ ⁻¹' {y}) :=
    Set.disjoint_left.mpr fun s hsx hsy => hxy (hsx.symm.trans hsy)
  obtain ⟨U, V, hU, hV, hUx, hVy, hUV⟩ :=
    normal_separation (hxs.preimage hq) (hys.preimage hq) hdisj
  let U' := (toPtR (K := K) W₀ '' Uᶜ)ᶜ
  let V' := (toPtR (K := K) W₀ '' Vᶜ)ᶜ
  refine ⟨U', V', (hcl Uᶜ hU.isClosed_compl).isOpen_compl, (hcl Vᶜ hV.isClosed_compl).isOpen_compl,
    ?_, ?_, ?_⟩
  · rintro ⟨s, hsU, rfl⟩; exact hsU (hUx rfl)
  · rintro ⟨s, hsV, rfl⟩; exact hsV (hVy rfl)
  · refine Set.disjoint_left.mpr fun z hzU hzV => ?_
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ z
    have hsU : s ∈ U := by by_contra h; exact hzU ⟨s, h, rfl⟩
    have hsV : s ∈ V := by by_contra h; exact hzV ⟨s, h, rfl⟩
    exact Set.disjoint_left.mp hUV hsU hsV

/-- `intTop = projTop` once `R` is an open subring of `K` and `algebraMap R K` is an embedding. -/
lemma intTop_eq_projTop {π : R} (hπ : Irreducible π)
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    intTop (K := K) W₀ = projTop (W₀.map (algebraMap R K)) := by
  let W := W₀.map (algebraMap R K)
  symm
  apply le_antisymm
  · -- `projTop ≤ intTop`: `toPtK W` is continuous into `intTop` via local rescaling.
    refine continuous_iff_coinduced_le.mp ?_
    letI := intTop (K := K) W₀
    rw [continuous_iff_continuousAt]
    intro p₀
    -- Scale `p₀` into `R³` by a fixed power `π^M`.
    obtain ⟨c, q₀, _, hq₀⟩ := exists_primitive_rep hπ p₀.1 p₀.2.1
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (c : K)
    obtain ⟨k, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero b.2) hπ
    -- Simpler: pick `M` directly so `algebraMap R K (π^M) * p₀.1 i ∈ range (algebraMap R K)`.
    have hmul : ∀ i, ∃ M : ℕ, algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := by
      intro i
      obtain ⟨⟨ai, bi⟩, hbi⟩ := IsLocalization.surj (nonZeroDivisors R) (p₀.1 i)
      obtain ⟨ki, ui, hbi'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero bi.2) hπ
      refine ⟨ki, ai * (ui⁻¹ : Rˣ), ?_⟩
      have hne_u : algebraMap R K (ui : R) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom ui).ne_zero
      rw [map_mul, show algebraMap R K (π ^ ki) * p₀.1 i =
          algebraMap R K (ui⁻¹ : Rˣ) * (algebraMap R K (bi : R) * p₀.1 i) by
        rw [hbi', map_mul, map_units_inv]; field_simp [hne_u]]
      rw [mul_comm (algebraMap R K (bi : R)) (p₀.1 i), hbi, map_units_inv]
      field_simp [hne_u]
    let M : ℕ := max ((hmul 0).choose) (max ((hmul 1).choose) ((hmul 2).choose))
    have hM_mem : ∀ i : Fin 3,
        algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := fun i => by
      have hle : (hmul i).choose ≤ M := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨r, hr⟩ := (hmul i).choose_spec
      refine ⟨π ^ (M - (hmul i).choose) * r, ?_⟩
      rw [map_mul, hr, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
    let V : Set (SK W) :=
      ⋂ i : Fin 3, (fun p : SK W => algebraMap R K (π ^ M) * p.1 i) ⁻¹'
        Set.range (algebraMap R K)
    have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
      hopen.preimage (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    have hp₀V : p₀ ∈ V := Set.mem_iInter.mpr hM_mem
    let F : V → Fin 3 → R := fun p i => (Set.mem_iInter.mp p.2 i).choose
    have hF_spec : ∀ p : V, ∀ i : Fin 3,
        algebraMap R K (F p i) = algebraMap R K (π ^ M) * p.1.1 i :=
      fun p i => (Set.mem_iInter.mp p.2 i).choose_spec
    have hF_cont : Continuous F := continuous_pi fun i => by
      rw [hemb.continuous_iff]
      have : (algebraMap R K ∘ fun p : V => F p i) =
          fun p : V => algebraMap R K (π ^ M) * p.1.1 i := funext fun p => hF_spec p i
      rw [this]
      exact continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
    have hF_ne : F ⟨p₀, hp₀V⟩ ≠ 0 := by
      intro h0; apply p₀.2.1; ext i
      have := hF_spec ⟨p₀, hp₀V⟩ i
      rw [show F ⟨p₀, hp₀V⟩ i = 0 from congrFun h0 i, map_zero] at this
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      exact (mul_eq_zero.mp this.symm).resolve_left hπM
    obtain ⟨U, hU, hp₀U, m, g, hgU, hfg, hprim⟩ :=
      exists_open_nhd_primitive hπ F hF_cont ⟨p₀, hp₀V⟩ hF_ne
    let U' : Set (SK W) := Subtype.val '' U
    have hU' : IsOpen U' := hV.isOpenMap_subtype_val U hU
    have hp₀U' : p₀ ∈ U' := ⟨⟨p₀, hp₀V⟩, hp₀U, rfl⟩
    let gSR : U → SR W₀ := fun p =>
      ⟨g p.1, hprim p.1 p.2, by
        apply IsFractionRing.injective R K; rw [map_zero, ← wPoly_map]
        have hπm : algebraMap R K (π ^ m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
        have hscale : (fun i => algebraMap R K (π ^ m) * algebraMap R K (g p.1 i)) =
            fun i => algebraMap R K (π ^ M) * p.1.1.1 i := funext fun i => by
          rw [← map_mul, ← hfg p.1 p.2 i, hF_spec p.1 i]
        have h0 : algebraMap R K (π ^ m) ^ 3 * wPoly W (fun i => algebraMap R K (g p.1 i)) = 0 := by
          rw [← wPoly_smul, hscale, wPoly_smul, p.1.1.2.2, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hπm)⟩
    have hgSR_cont : Continuous gSR := (continuousOn_iff_continuous_restrict.mp hgU).subtype_mk _
    have hagree : ∀ p : U, toPtK W p.1.1 = toPtR (K := K) W₀ (gSR p) := fun p => by
      apply WeierstrassCurve.Projective.Point.ext; apply Quotient.sound
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      have hπm : algebraMap R K (π ^ m) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
      refine ⟨Units.mk0 (algebraMap R K (π ^ m) / algebraMap R K (π ^ M))
        (div_ne_zero hπm hπM), funext fun i => ?_⟩
      have h1 := hF_spec p.1 i
      rw [hfg p.1 p.2 i, map_mul] at h1
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      show algebraMap R K (π ^ m) / algebraMap R K (π ^ M) * algebraMap R K (g p.1 i) = _
      rw [div_mul_eq_mul_div, div_eq_iff hπM]
      linear_combination h1
    have hcont_on : @ContinuousOn (SK W) W.Point _ (intTop (K := K) W₀) (toPtK W) U' := by
      letI := intTop (K := K) W₀
      let e : U' ≃ₜ U :=
        { toFun := fun p => ⟨⟨p.1, let ⟨q, _, hq⟩ := p.2; hq ▸ q.2⟩,
            by obtain ⟨q, hqU, hq⟩ := p.2; convert hqU using 1; exact Subtype.ext (by first | exact hq.symm | exact hq)⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            first
              | (apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val)
              | fun_prop
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      rw [continuousOn_iff_continuous_restrict]
      have : U'.domRestrict (toPtK W) = (toPtR (K := K) W₀ ∘ gSR) ∘ e :=
        funext fun p => hagree (e p)
      rw [this]
      exact (continuous_coinduced_rng.comp hgSR_cont).comp e.continuous
    exact @ContinuousOn.continuousAt _ _ _ (intTop (K := K) W₀) _ _ _ hcont_on (hU'.mem_nhds hp₀U')
  · -- `intTop ≤ projTop`: `toPtR = toPtK ∘ incl` is continuous into `projTop`.
    refine continuous_iff_coinduced_le.mp ?_
    have hincl : Continuous (fun s : SR W₀ =>
        (⟨fun i => algebraMap R K (s.1 i),
          by
            obtain ⟨i, hi⟩ := s.2.1
            intro h0
            exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero (congrFun h0 i),
          by rw [wPoly_map, s.2.2, map_zero]⟩ : SK W)) :=
      (continuous_pi fun i => hemb.continuous.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    exact @Continuous.comp _ _ _ _ _ (projTop W) _ _ continuous_coinduced_rng hincl

/-- A linear shift `shiftVec r t` is a homeomorphism for `projTop`. -/
lemma continuous_shiftPts (W : WeierstrassCurve.Projective K) [W.IsElliptic] (r t : K)
    [(shiftW W r t).IsElliptic] :
    @Continuous W.Point (shiftW W r t).Point (projTop W) (projTop (shiftW W r t))
      (fun P => { point := ⟦shiftVec r t (Quotient.out P.point)⟧, nonsingular := (by
        have hns := P.nonsingular; rw [← Quotient.out_eq P.point] at hns
        have h0 : shiftVec r t (Quotient.out P.point) ≠ 0 := by
          intro h; apply (ne_zero_of_nonsingular hns)
          all_goals (refine (shiftVec_inv r t (Quotient.out P.point)).symm.trans ?_
                     rw [h]; first | done | (ext i; fin_cases i <;> simp [shiftVec]))
        exact nonsingular_of_wPoly_zero _ h0 (by
          rw [wPoly_shiftVec]
          simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1)) }) := by
  letI := projTop W
  letI := projTop (shiftW W r t)
  refine continuous_coinduced_dom.mpr ?_
  let f : SK W → SK (shiftW W r t) := fun p =>
    ⟨shiftVec r t p.1,
     fun h => p.2.1 (by rw [← shiftVec_inv r t p.1, h]; ext i; fin_cases i <;> simp [shiftVec]),
     by rw [wPoly_shiftVec, p.2.2]⟩
  have hc : ∀ j : Fin 3, Continuous fun p : SK W => p.1 j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  have hf : Continuous f :=
    (continuous_pi fun i => by
      fin_cases i <;> simp [f, shiftVec] <;>
        first
          | exact (hc 0).sub (continuous_const.mul (hc 2))
          | exact (hc 1).sub (continuous_const.mul (hc 2))
          | exact hc 2).subtype_mk _
  -- 12-21: congr instead of rewriting with a hand copy of the map (Point's `point` is implicit at this pin)
  refine (continuous_coinduced_rng.comp hf).congr fun p => ?_
  apply WeierstrassCurve.Projective.Point.ext
  obtain ⟨c, hc'⟩ := Quotient.exact (Quotient.out_eq (toPtK W p).point)
  symm
  apply Quotient.sound
  refine ⟨c, funext fun i => ?_⟩
  have := fun j => congrFun hc' j
  fin_cases i <;> simp [f, shiftVec, Units.smul_def, ← this 0, ← this 1, ← this 2] <;> ring

/-- Continuous maps into `SK W` compose with `toPtK W` to give continuous maps into `projTop W`. -/
lemma continuousAt_toPtK_of_formula {X : Type*} [TopologicalSpace X]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic]
    {f : X → W.Point} {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (F : X → Fin 3 → K) (hF : ContinuousOn F U)
    (hFne : ∀ x ∈ U, F x ≠ 0) (hFW : ∀ x ∈ U, wPoly W (F x) = 0)
    (hagree : ∀ x ∈ U, (f x).point = ⟦F x⟧) :
    @ContinuousAt X W.Point _ (projTop W) f x₀ := by
  letI := projTop W
  have hco : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_restrict]
    let FU : U → SK W := fun x => ⟨F x.1, hFne x.1 x.2, hFW x.1 x.2⟩
    have hFU : Continuous FU := (continuousOn_iff_continuous_restrict.mp hF).subtype_mk _
    have heq : U.domRestrict f = toPtK W ∘ FU :=
      funext fun x => WeierstrassCurve.Projective.Point.ext (hagree x.1 x.2)
    rw [heq]
    exact continuous_coinduced_rng.comp hFU
  exact hco.continuousAt (hU.mem_nhds hx₀)


/-- E0 (points with nonsingular reduction) is open for `intTop` (Obligation Master 12-21: the piece `Q4a_E0_open`, which no
file had). Its preimage in `SR` is `{s | reduction of s nonsingular}`: a nonsingular reduction makes any representative
primitive, `toPtR_eq_iff` makes it a unit multiple of `s`, and nonsingularity is invariant under unit scaling. That set is
the preimage of a set in the discrete space `Fin 3 → k` under the continuous map `s ↦ residue ∘ s`. -/
lemma isOpen_E0_intTop {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R)
    [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsOpen (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀)
      {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [intTop, isOpen_coinduced]
  have hwe : ∀ (W : WeierstrassCurve.Projective K) (p : Fin 3 → K), W.Equation p ↔ wPoly W p = 0 := by
    intro W p; rw [WeierstrassCurve.Projective.equation_iff]; rfl
  have hset : (toPtR (K := K) W₀) ⁻¹' {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} =
      (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) ⁻¹'
        {x | (W₀.map (IsLocalRing.residue R)).Nonsingular x} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, hns⟩
      have hq0 : (fun i => IsLocalRing.residue R (q i)) ≠ 0 := ne_zero_of_nonsingular hns
      obtain ⟨i, hi⟩ : ∃ i, IsLocalRing.residue R (q i) ≠ 0 := by
        by_contra h; push_neg at h; exact hq0 (funext h)
      have hunit : IsUnit (q i) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
      have hpt : (⟦fun i => algebraMap R K (s.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
          ⟦fun i => algebraMap R K (q i)⟧ := hq
      have hsK : (W₀.map (algebraMap R K)).Equation (fun i => algebraMap R K (s.1 i)) := by
        rw [hwe, wPoly_map, s.2.2, map_zero]
      have hqK := (WeierstrassCurve.Projective.equation_of_equiv (Quotient.exact hpt)).mp hsK
      have hqW : wPoly W₀ q = 0 := by
        apply IsFractionRing.injective R K
        rw [map_zero, ← wPoly_map, ← hwe]; exact hqK
      let sq : SR W₀ := ⟨q, ⟨i, hunit⟩, hqW⟩
      have heq : toPtR (K := K) W₀ s = toPtR (K := K) W₀ sq := WeierstrassCurve.Projective.Point.ext hpt
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s sq).mp heq
      have hsc : (fun j => IsLocalRing.residue R (q j)) =
          (IsLocalRing.residue R (u : R)) • (fun j => IsLocalRing.residue R (s.1 j)) :=
        funext fun j => by simp [show q j = (u : R) * s.1 j from hu j, map_mul]
      rw [hsc] at hns
      exact (WeierstrassCurve.Projective.nonsingular_smul _ (u.isUnit.map (IsLocalRing.residue R))).mp hns
    · intro hs; exact ⟨s.1, rfl, hs⟩
  have hcont : Continuous (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) :=
    continuous_pi fun i => (continuous_residue hπ).comp ((continuous_apply i).comp continuous_subtype_val)
  rw [hset]
  exact hcont.isOpen_preimage _ (isOpen_discrete _)

/-- Translation by `R` is continuous at every point other than `R`: one `addXYZ` formula, nonvanishing near `P₀`
(via `continuousAt_toPtK_of_formula` on `SK W`, the open set `cross3 · r ≠ 0`, `add_of_not_equiv`, `nonsingular_add`).
Named hole (Obligation Master route 12-21); everything below it is checked. -/
lemma toPtK_surjective (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    Function.Surjective (toPtK W) := fun P => by
  have hns : W.Nonsingular (Quotient.out P.point) := by
    have := P.nonsingular; rwa [← Quotient.out_eq P.point] at this
  have hwe : W.Equation (Quotient.out P.point) := hns.1
  refine ⟨⟨Quotient.out P.point, ne_zero_of_nonsingular hns, ?_⟩, ?_⟩
  · rw [WeierstrassCurve.Projective.equation_iff] at hwe; exact hwe
  · exact WeierstrassCurve.Projective.Point.ext (Quotient.out_eq P.point)

open scoped WeierstrassCurve.Projective in
lemma continuousAt_add_right_of_ne (W : WeierstrassCurve.Projective K) [W.IsElliptic] (R P₀ : W.Point)
    (h : P₀ ≠ R) : @ContinuousAt W.Point W.Point (projTop W) (projTop W) (fun P => P + R) P₀ := by
  letI := projTop W
  obtain ⟨r, rfl⟩ := toPtK_surjective W R
  have hwp : ∀ p : Fin 3 → K, wPoly W p = 0 ↔ W.Equation p := fun p => by
    rw [WeierstrassCurve.Projective.equation_iff]; rfl
  -- toPtK s = toPtK r  <->  cross3 s r = 0
  have heqv : ∀ s : SK W, toPtK W s = toPtK W r ↔ cross3 s.1 r.1 = 0 := fun s => by
    constructor
    · intro hs
      have hpt : (⟦s.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦r.1⟧ :=
        congrArg WeierstrassCurve.Projective.Point.point hs
      obtain ⟨c, hc⟩ := Quotient.exact hpt
      rw [← hc]; ext i; fin_cases i <;> simp [cross3, Units.smul_def] <;> ring
    · intro h0
      exact WeierstrassCurve.Projective.Point.ext (Quotient.sound (equiv_of_cross3_eq_zero s.2.1 r.2.1 h0))
  -- V = {P | P ≠ toPtK r} is open
  have hV : IsOpen {P : W.Point | P ≠ toPtK W r} := by
    have hc : IsClosed {P : W.Point | P = toPtK W r} := by
      refine isClosed_coinduced.mpr ?_
      have : toPtK W ⁻¹' {P | P = toPtK W r} = (fun s : SK W => cross3 s.1 r.1) ⁻¹' {0} := by
        ext s; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]; exact heqv s
      rw [this]
      refine isClosed_singleton.preimage ?_
      have hpoly : Continuous fun p : Fin 3 → K => cross3 p r.1 :=
        continuous_pi fun i => by fin_cases i <;> simp [cross3] <;> fun_prop
      exact hpoly.comp continuous_subtype_val
    exact hc.isOpen_compl
  -- on V, translation is toPtK of the addXYZ formula
  have hq : Topology.IsQuotientMap (toPtK W) := { surjective := toPtK_surjective W, eq_coinduced := rfl }
  have hq' := hq.restrictPreimage_isOpen hV
  have hcontOn : ContinuousOn (fun P : W.Point => P + toPtK W r) {P | P ≠ toPtK W r} := by
    rw [continuousOn_iff_continuous_restrict, hq'.continuous_iff]
    let F : (toPtK W ⁻¹' {P | P ≠ toPtK W r}) → SK W := fun s =>
      ⟨W.addXYZ s.1.1 r.1, by
        have hns := WeierstrassCurve.Projective.nonsingular_add
          (nonsingular_of_wPoly_zero W s.1.2.1 s.1.2.2) (nonsingular_of_wPoly_zero W r.2.1 r.2.2)
        have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
        rw [WeierstrassCurve.Projective.add_of_not_equiv hne] at hns
        exact ⟨ne_zero_of_nonsingular hns, (hwp _).mpr hns.1⟩⟩
    have hpoly : Continuous fun p : Fin 3 → K => W.addXYZ p r.1 :=
      continuous_pi fun i => by
        fin_cases i <;> simp [WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addX,
          WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.addZ,
          WeierstrassCurve.Projective.negAddY, WeierstrassCurve.Projective.negY] <;> fun_prop
    have hF : Continuous F :=
      (hpoly.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    refine (continuous_coinduced_rng.comp hF).congr fun s => ?_
    apply WeierstrassCurve.Projective.Point.ext
    have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
    show (⟦W.addXYZ s.1.1 r.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦W.add s.1.1 r.1⟧
    rw [WeierstrassCurve.Projective.add_of_not_equiv hne]
  exact hcontOn.continuousAt (hV.mem_nhds h)

/-- Translation by `Q` is continuous everywhere WITHOUT a second addition law: away from `Q` use `addXYZ(·, Q)`; at
`P₀ = Q` factor `τ_Q = τ_{Q-R} ∘ τ_R` through any `R ≠ Q` with `Q + R ≠ Q - R`, so both factors are evaluated off their
diagonals. Such an `R` exists unless `E(K_v)` has at most 5 points, where the quotient is finite outright. -/
lemma continuous_add_right_of_aux (W : WeierstrassCurve.Projective K) [W.IsElliptic] (Q : W.Point)
    (hR : ∃ R : W.Point, R ≠ Q ∧ Q + R ≠ Q - R) :
    @Continuous W.Point W.Point (projTop W) (projTop W) (fun P => P + Q) := by
  letI := projTop W
  rw [continuous_iff_continuousAt]
  intro P₀
  by_cases h : P₀ = Q
  · subst h
    obtain ⟨R, hRQ, h2⟩ := hR
    have hfac : (fun P : W.Point => P + P₀) = (fun P => P + (P₀ - R)) ∘ (fun P => P + R) := by
      funext P; simp only [Function.comp]; abel
    rw [hfac]
    exact ContinuousAt.comp (continuousAt_add_right_of_ne W (P₀ - R) (P₀ + R) h2)
      (continuousAt_add_right_of_ne W R P₀ (Ne.symm hRQ))
  · exact continuousAt_add_right_of_ne W Q P₀ h

end TopCurve

