import Mathlib

/-! The Pontryagin dual of an I-power-torsion module is I-adically Hausdorff: if every v in V is killed by
some I^n, then X = Hom(V, Q/Z) (Mathlib's CharacterModule, an R-module by (r c)(v) = c(r v)) is I-adically
Hausdorff - the separatedness half of the completeness that complete Nakayama (I120c) needs for the compact
Iwasawa module X = Sel_{p^infty}(E/Q_infty)^dual. -/

open CharacterModule

theorem smul_top_vanishes {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (J : Ideal R) (v : V)
    (hv : ∀ a ∈ J, a • v = 0) (c : CharacterModule V) (hc : c ∈ J • (⊤ : Submodule R (CharacterModule V))) :
    c v = 0 := by
  let K : Submodule R (CharacterModule V) :=
    { carrier := {d | ∀ r : R, d (r • v) = 0}
      add_mem' := fun {d₁ d₂} h₁ h₂ r => by
        show d₁ (r • v) + d₂ (r • v) = 0
        rw [h₁ r, h₂ r, add_zero]
      zero_mem' := fun r => rfl
      smul_mem' := fun s d hd r => by
        rw [CharacterModule.smul_apply, smul_smul]; exact hd (s * r) }
  have hle : J • (⊤ : Submodule R (CharacterModule V)) ≤ K := by
    rw [Submodule.smul_le]
    intro a ha d _ r
    rw [CharacterModule.smul_apply, smul_smul, mul_comm, ← smul_smul, hv a ha, smul_zero, map_zero]
  have := hle hc 1
  rwa [one_smul] at this

/-- **the dual of an I-power-torsion module is I-adically Hausdorff.** -/
theorem charModule_isHausdorff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (I : Ideal R)
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ I ^ n, a • v = 0) : IsHausdorff I (CharacterModule V) := by
  refine ⟨fun c hc => ?_⟩
  ext v
  obtain ⟨n, hn⟩ := hV v
  exact smul_top_vanishes (I ^ n) v hn c ((SModEq.zero).mp (hc n))


/-- **characters vanishing on V[J] lie in J X** for J = (f_1, .., f_r): such a character factors through
v |-> (f_i v)_i, extends to V^r (Q/Z injective), and so equals sum_i f_i D_i. -/
theorem mem_smul_top_of_vanish {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} [Fintype ι] (f : ι → R) (d : CharacterModule V)
    (hd : ∀ v : V, (∀ i, f i • v = 0) → d v = 0) :
    d ∈ Ideal.span (Set.range f) • (⊤ : Submodule R (CharacterModule V)) := by
  classical
  let φ : V →+ (ι → V) :=
    { toFun := fun v i => f i • v
      map_zero' := by funext i; exact smul_zero _
      map_add' := fun v w => by funext i; exact smul_add _ _ _ }
  have hker : φ.ker ≤ d.ker := fun v hv => hd v fun i => congrFun ((AddMonoidHom.mem_ker).mp hv) i
  let d₀ : V ⧸ φ.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift φ.ker d hker
  let e := QuotientAddGroup.quotientKerEquivRange φ
  let d₁ : φ.range →+ AddCircle (1 : ℚ) := d₀.comp e.symm.toAddMonoidHom
  obtain ⟨D, hD⟩ := dual_surjective_of_injective (R := ℤ) (φ.range.subtype.toIntLinearMap)
    Subtype.val_injective d₁
  -- D : (ι → V) →+ Q/Z, D restricted to range phi = d1
  have hdD : ∀ v, d v = D (φ v) := by
    intro v
    have h1 := congrArg (fun g : φ.range →+ AddCircle (1 : ℚ) => g ⟨φ v, AddMonoidHom.mem_range.mpr ⟨v, rfl⟩⟩) hD
    have h2 : e.symm ⟨φ v, AddMonoidHom.mem_range.mpr ⟨v, rfl⟩⟩ = (v : V ⧸ φ.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    change D (φ v) = d₀ (e.symm _) at h1
    rw [h1, h2]; rfl
  let Di : ι → CharacterModule V := fun i => D.comp (AddMonoidHom.single (fun _ => V) i)
  have hsum : d = ∑ i, f i • Di i := by
    ext v
    rw [hdD v]
    have hv : φ v = ∑ i, Pi.single i (f i • v) := by
      funext j; simp [φ, Finset.sum_apply, Pi.single_apply]
    let ev : CharacterModule V →+ AddCircle (1 : ℚ) :=
      { toFun := fun c => c v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [hv, map_sum, show (∑ i, f i • Di i) v = ev (∑ i, f i • Di i) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show D (Pi.single i (f i • v)) = (f i • Di i) v
    rw [CharacterModule.smul_apply]; rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) Submodule.mem_top

#print axioms charModule_isHausdorff
#print axioms mem_smul_top_of_vanish
