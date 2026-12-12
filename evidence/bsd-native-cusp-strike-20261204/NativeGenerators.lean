import NativeAnalytic

open scoped MatrixGroups ModularForm
open Matrix SpecialLinearGroup

namespace BSDNative

def nativeStabilizer (E : WeierstrassCurve ℚ) : Subgroup SL(2, ℤ) where
  carrier := {g | F E ∣[(2 : ℤ)] g = F E}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' {g h} hg hh := by
    change F E ∣[(2 : ℤ)] (g * h) = F E
    rw [SlashAction.slash_mul, show F E ∣[(2 : ℤ)] g = F E from hg]
    exact hh
  inv_mem' {g} hg := by
    change F E ∣[(2 : ℤ)] g⁻¹ = F E
    calc
      _ = (F E ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] g⁻¹ := by
        rw [show F E ∣[(2 : ℤ)] g = F E from hg]
      _ = F E := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

theorem gamma0_finite_generators (N : ℕ+) :
    ∃ S : Set SL(2, ℤ), S.Finite ∧ Subgroup.closure S = CongruenceSubgroup.Gamma0 (N : ℕ) := by
  letI : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨{ModularGroup.S, ModularGroup.T}, SpecialLinearGroup.SL2Z_generators, by simp⟩
  letI : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hfg : Group.FG (CongruenceSubgroup.Gamma0 (N : ℕ)) := inferInstance
  obtain ⟨S, hS, hF⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hfg)
  exact ⟨S, hF, hS⟩

theorem slashLaw_iff_generators (E : WeierstrassCurve ℚ) (N : ℕ+)
    (S : Set SL(2, ℤ)) (hS : Subgroup.closure S = CongruenceSubgroup.Gamma0 (N : ℕ)) :
    SlashLaw E N ↔ ∀ g ∈ S, F E ∣[(2 : ℤ)] g = F E := by
  constructor
  · intro h g hg
    have hg' : g ∈ CongruenceSubgroup.Gamma0 (N : ℕ) := hS ▸ Subgroup.subset_closure hg
    exact h _ (Subgroup.mem_map.mpr ⟨g, hg', rfl⟩)
  · intro h g hg
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
    have hle : Subgroup.closure S ≤ nativeStabilizer E :=
      (Subgroup.closure_le _).mpr h
    exact hle (hS.symm ▸ hg')

theorem entire_of_generator_checks (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ+) (S : Set SL(2, ℤ)) (hS : Subgroup.closure S = CongruenceSubgroup.Gamma0 (N : ℕ))
    (h : ∀ g ∈ S, F E ∣[(2 : ℤ)] g = F E) :
    ∃ L, HasseWeil.HasAnalyticContinuation E L := by
  exact ⟨_, entire_of_slashLaw E N ((slashLaw_iff_generators E N S hS).mpr h)⟩

#print axioms gamma0_finite_generators
#print axioms slashLaw_iff_generators
#print axioms entire_of_generator_checks

end BSDNative
