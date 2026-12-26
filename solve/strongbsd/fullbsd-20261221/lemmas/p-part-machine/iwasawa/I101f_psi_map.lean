import Mathlib

/-! Divisibility by pi^e is detected after localizing at (pi): if algebraMap c lies in (pi^e) L for an
abstract localization L of R at the prime (pi), then pi^e | c in R. Stated for an abstract IsLocalization
so the instance structure of L is generic. -/

theorem dvd_of_algebraMap_mem_span {R L : Type*} [CommRing R] [IsDomain R] [CommRing L] [Algebra R L]
    {π : R} (hπ : Prime π) [(Ideal.span {π}).IsPrime]
    [IsLocalization.AtPrime L (Ideal.span {π})] (e : ℕ) (c : R)
    (hc : algebraMap R L c ∈ Ideal.span {algebraMap R L (π ^ e)}) : π ^ e ∣ c := by
  have hmap : Ideal.span {algebraMap R L (π ^ e)} = Ideal.map (algebraMap R L) (Ideal.span {π ^ e}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, IsLocalization.mem_map_algebraMap_iff (Ideal.span {π}).primeCompl] at hc
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := hc
  simp only at h
  rw [← map_mul] at h
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (Ideal.span {π}).primeCompl L).mp h
  have hdvd : π ^ e ∣ (u : R) * (c * s) := by
    rw [hu]; exact Dvd.dvd.mul_left (Ideal.mem_span_singleton.mp ha) _
  have hnu : ¬ π ∣ (u : R) := fun h => u.2 (Ideal.mem_span_singleton.mpr h)
  have hns : ¬ π ∣ s := fun h => hs (Ideal.mem_span_singleton.mpr h)
  have h1 := hπ.pow_dvd_of_dvd_mul_left e hnu hdvd
  exact hπ.pow_dvd_of_dvd_mul_right e hns h1


section Psi
variable {R L V : Type*} [CommRing R] [IsDomain R] [CommRing L] [Algebra R L]
  {π : R} [(Ideal.span {π}).IsPrime] [IsLocalization.AtPrime L (Ideal.span {π})]
  [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower R L V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
  (φ : V ≃ₗ[L] (∀ i, L ⧸ Ideal.span {algebraMap R L (π ^ e i)}))

/-- the generator w_i = phi^-1 (unit vector i). -/
noncomputable def psiGen (i : ι) : V := φ.symm (Pi.single i 1)

theorem phi_smul_R (r : R) (v : V) : φ (r • v) = r • φ v := by
  rw [← algebraMap_smul L r v, map_smul, algebraMap_smul]

theorem psiGen_killed (i : ι) : (π ^ e i) • psiGen e φ i = 0 := by
  apply φ.injective
  rw [phi_smul_R, psiGen, LinearEquiv.apply_symm_apply, map_zero]
  ext j
  by_cases hij : j = i
  · subst hij
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, ← algebraMap_smul L, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero, Pi.zero_apply]

/-- the i-th component R/(pi^e_i) -> V, c |-> c w_i. -/
noncomputable def psiComp (i : ι) : (R ⧸ Ideal.span {π ^ e i}) →ₗ[R] V :=
  (Ideal.span {π ^ e i}).liftQ (LinearMap.toSpanSingleton R V (psiGen e φ i)) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, psiGen_killed, smul_zero])

theorem psiComp_mk (i : ι) (c : R) : psiComp e φ i (Ideal.Quotient.mk _ c) = c • psiGen e φ i := rfl

/-- the comparison map Psi : prod_i R/(pi^e_i) -> V, c |-> sum_i c_i w_i. -/
noncomputable def psiMap : (∀ i, R ⧸ Ideal.span {π ^ e i}) →ₗ[R] V :=
  ∑ i, psiComp e φ i ∘ₗ LinearMap.proj i

theorem psiMap_mk (c : ∀ i, R) :
    psiMap e φ (fun i => Ideal.Quotient.mk _ (c i)) = ∑ i, c i • psiGen e φ i := by
  rw [psiMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => psiComp_mk e φ i (c i)

theorem phi_smul_gen_apply (i j : ι) (c : R) :
    φ (c • psiGen e φ i) j = if i = j then Ideal.Quotient.mk _ (algebraMap R L c) else 0 := by
  rw [phi_smul_R, psiGen, LinearEquiv.apply_symm_apply, Pi.smul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, if_pos rfl, ← algebraMap_smul L, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq]
  · rw [Pi.single_eq_of_ne (Ne.symm hij), smul_zero, if_neg hij]

theorem phi_psiMap_apply (c : ∀ i, R) (j : ι) :
    φ (psiMap e φ (fun i => Ideal.Quotient.mk _ (c i))) j =
      Ideal.Quotient.mk _ (algebraMap R L (c j)) := by
  rw [psiMap_mk, map_sum, Finset.sum_apply, Finset.sum_congr rfl (fun i _ => phi_smul_gen_apply e φ i j (c i)),
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- **Psi is injective**. -/
theorem psiMap_injective (hπ : Prime π) : Function.Injective (psiMap e φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  choose c hc using fun i => Ideal.Quotient.mk_surjective (x i)
  have hx' : x = fun i => Ideal.Quotient.mk _ (c i) := funext fun i => (hc i).symm
  rw [hx'] at hx ⊢
  funext j
  have h := congrFun (congrArg φ hx) j
  rw [phi_psiMap_apply, map_zero, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_of_algebraMap_mem_span hπ (e j) (c j) h

/-- **Psi(E) generates V up to (pi)-units**: every y has t outside (pi) with t y in the range of Psi. -/
theorem psiMap_generates (y : V) :
    ∃ t : R, t ∉ Ideal.span {π} ∧ t • y ∈ LinearMap.range (psiMap e φ) := by
  classical
  choose ℓ hℓ using fun j => Ideal.Quotient.mk_surjective (φ y j)
  choose x hs using fun j => IsLocalization.mk'_surjective (S := L) (Ideal.span {π}).primeCompl (ℓ j)
  let a : ι → R := fun j => (x j).1
  let s : ι → (Ideal.span {π}).primeCompl := fun j => (x j).2
  have hs' : ∀ j, IsLocalization.mk' L (a j) (s j) = ℓ j := fun j => hs j
  let t : R := ∏ j, (s j : R)
  have ht : t ∈ (Ideal.span {π}).primeCompl := Submonoid.prod_mem _ fun j _ => (s j).2
  refine ⟨t, ht, fun i => Ideal.Quotient.mk _ (a i * ∏ k ∈ Finset.univ.erase i, (s k : R)), ?_⟩
  apply φ.injective
  funext j
  rw [phi_psiMap_apply, phi_smul_R, Pi.smul_apply, ← hℓ j, ← algebraMap_smul L, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul]
  congr 1
  have ht' : t = (s j : R) * ∏ k ∈ Finset.univ.erase j, (s k : R) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [map_mul, ← hs' j, ht', map_mul]
  calc _ = algebraMap R L (∏ k ∈ Finset.univ.erase j, (s k : R)) *
        (IsLocalization.mk' L (a j) (s j) * algebraMap R L (s j : R)) := by
          rw [IsLocalization.mk'_spec]; ring
    _ = _ := by ring

end Psi

#print axioms psiGen_killed
#print axioms phi_psiMap_apply
#print axioms psiMap_injective
#print axioms psiMap_generates
