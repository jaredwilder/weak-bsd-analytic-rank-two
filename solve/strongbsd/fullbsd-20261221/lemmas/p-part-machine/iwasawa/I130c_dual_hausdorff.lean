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

#print axioms charModule_isHausdorff
