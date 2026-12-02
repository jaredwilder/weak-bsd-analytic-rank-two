import KrullKummer
/-! Sah's central-scalar vanishing argument in actual H¹. If an
element acts by -1 and is central modulo a subgroup, any cocycle
vanishing on that subgroup is a coboundary. This supplies a precise
restriction-detection criterion, before arithmetic Frobenius selection. -/
namespace CrossCloseSah
open groupCohomology
variable {F G M : Type} [Field F] [Group G] [AddCommGroup M] [Module F M]
    [DistribMulAction G M] [SMulCommClass G F M]

theorem cocycle_coboundary_of_scalar (h2 : (2:F)≠0) (z : G)
    (hz : ∀ x : M, z • x = -x)
    (c : G → M) (hc : IsCocycle₁ c)
    (hcomm : ∀ g, c (z*g)=c (g*z)) :
    IsCoboundary₁ c := by
  refine ⟨-(2:F)⁻¹ • c z,fun g => ?_⟩
  have hh := hcomm g
  rw [hc z g,hc g z,hz] at hh
  have hlin : (2:F) • c g = c z-g • c z := by
    rw [two_smul]
    apply eq_of_sub_eq_zero
    calc
      _ = (g • c z+c g)-(-c g+c z) := by abel
      _ = 0 := sub_eq_zero.mpr hh.symm 
  calc
    _ = (2:F)⁻¹ • (c z-g • c z) := by
      rw [smul_comm g,smul_sub,neg_smul,neg_smul]
      abel
    _ = c g := by rw [← hlin,smul_smul,inv_mul_cancel₀ h2,one_smul]

theorem comm_eq_of_subgroup_zero (N : Subgroup G) (z : G)
    (hcentral : ∀ g : G, (g*z)⁻¹*(z*g) ∈ N)
    (c : G → M) (hc : IsCocycle₁ c) (hN : ∀ n ∈ N, c n=0) :
    ∀ g, c (z*g)=c (g*z) := by
  intro g
  have he : z*g=(g*z)*((g*z)⁻¹*(z*g)) := by group
  calc
    c (z*g) = c ((g*z)*((g*z)⁻¹*(z*g))) := congrArg c he
    _ = c (g*z) := by rw [hc,hN _ (hcentral g),smul_zero,zero_add]

theorem H1_zero_of_restriction_zero (h2 : (2:F)≠0) (N : Subgroup G) (z : G)
    (hz : ∀ x : M, z • x = -x)
    (hcentral : ∀ g : G, (g*z)⁻¹*(z*g) ∈ N)
    (c : cocycles₁ (Rep.ofDistribMulAction F G M))
    (hN : ∀ n ∈ N, (c : G → M) n=0) :
    H1π (Rep.ofDistribMulAction F G M) c=0 := by
  have hc : IsCocycle₁ (G:=G) (A:=M) (c : G → M) :=
    isCocycle₁_of_mem_cocycles₁ (k:=F) (A:=M) _ c.property
  have hb := cocycle_coboundary_of_scalar h2 z hz (c : G → M) hc
    (comm_eq_of_subgroup_zero N z hcentral _ hc hN)
  exact (H1π_eq_zero_iff c).mpr (coboundariesOfIsCoboundary₁ (k:=F) hb).property

theorem H1_nonzero_detected_on_subgroup (h2 : (2:F)≠0) (N : Subgroup G) (z : G)
    (hz : ∀ x : M, z • x = -x)
    (hcentral : ∀ g : G, (g*z)⁻¹*(z*g) ∈ N)
    (c : cocycles₁ (Rep.ofDistribMulAction F G M))
    (hn : H1π (Rep.ofDistribMulAction F G M) c≠0) :
    ∃ n ∈ N, (c : G → M) n≠0 := by
  by_contra h
  push_neg at h
  exact hn (H1_zero_of_restriction_zero h2 N z hz hcentral c h)

#print axioms cocycle_coboundary_of_scalar
#print axioms comm_eq_of_subgroup_zero
#print axioms H1_zero_of_restriction_zero
#print axioms H1_nonzero_detected_on_subgroup
end CrossCloseSah
