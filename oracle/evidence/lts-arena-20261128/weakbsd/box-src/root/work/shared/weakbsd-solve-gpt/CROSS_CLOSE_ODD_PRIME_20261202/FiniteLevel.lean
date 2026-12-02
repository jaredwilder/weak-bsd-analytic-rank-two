import Heegner31Residual
/-! Pass actual continuous nonzero cocycle evaluations to a finite
normal intermediate extension via the genuine Krull topology.
No Chebotarev statement or local Tate reciprocity is postulated. -/
namespace CrossCloseFiniteLevel
open scoped Topology Pointwise
open Filter groupCohomology CrossCloseKrull CrossCloseSah CrossCloseKummerFp CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [Algebra.IsIntegral k L]
  [DecidableEq k] [DecidableEq L] [IsAlgClosed L]
variable (b : k)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem finite_normal_level_of_two_cocycles
    (c d : (L ≃ₐ[k] L) → T3 (L:=L) b)
    (hc : IsCocycle₁ c) (hd : IsCocycle₁ d)
    (hcc : LocallyConstantMap _ _ c) (hdd : LocallyConstantMap _ _ d) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧ Normal k E ∧
      ∀ n : L ≃ₐ[k] L, n ∈ E.fixingSubgroup → c n=0 ∧ d n=0 := by
  have hc1 : c 1=0 := map_one_of_isCocycle₁ hc
  have hd1 : d 1=0 := map_one_of_isCocycle₁ hd
  have he : {n : L ≃ₐ[k] L | c n=0 ∧ d n=0} ∈ 𝓝 (1 : L ≃ₐ[k] L) := by
    filter_upwards [hcc 1,hdd 1] with n hn hm
    exact ⟨hn.trans hc1,hm.trans hd1⟩
  obtain ⟨E,hfin,hnorm,hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal k L _).mp he
  exact ⟨E,hfin,hnorm,fun n hn => hsub hn⟩

theorem right_coset_constant
    (c : (L ≃ₐ[k] L) → T3 (L:=L) b)
    (hc : IsCocycle₁ c) (E : IntermediateField k L)
    (hzero : ∀ n ∈ E.fixingSubgroup, c n=0)
    (g n : L ≃ₐ[k] L) (hn : n∈E.fixingSubgroup) : c (g*n)=c g := by
  rw [hc g n,hzero n hn,smul_zero,zero_add]

theorem finite_level_simultaneous
    (hb : b≠0) (h3 : ¬IsSquare (3:k))
    (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) (L ≃ₐ[k] L) (T3 (L:=L) b)))
    (hc : H1π _ c≠0) (hd : H1π _ d≠0)
    (hcc : LocallyConstantMap _ _ (c : (L ≃ₐ[k] L) → T3 (L:=L) b))
    (hdd : LocallyConstantMap _ _ (d : (L ≃ₐ[k] L) → T3 (L:=L) b)) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧ Normal k E ∧
      ∃ g : L ≃ₐ[k] L, g ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) ∧
        ∀ n ∈ E.fixingSubgroup,
          (c : (L ≃ₐ[k] L) → T3 (L:=L) b) (g*n)≠0 ∧
          (d : (L ≃ₐ[k] L) → T3 (L:=L) b) (g*n)≠0 := by
  let cf : (L ≃ₐ[k] L) → T3 (L:=L) b := c
  let df : (L ≃ₐ[k] L) → T3 (L:=L) b := d
  have hC : IsCocycle₁ cf := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  have hD : IsCocycle₁ df := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ d.property
  obtain ⟨E,hfin,hnorm,hzero⟩ := finite_normal_level_of_two_cocycles b cf df hC hD hcc hdd
  obtain ⟨g,hg,hcg,hdg⟩ := true_three_torsion_simultaneous b hb h3 c d hc hd
  refine ⟨E,hfin,hnorm,g,hg,fun n hn => ?_⟩
  change cf (g*n)≠0 ∧ df (g*n)≠0
  rw [right_coset_constant b cf hC E (fun n hn => (hzero n hn).1) g n hn,
    right_coset_constant b df hD E (fun n hn => (hzero n hn).2) g n hn]
  exact ⟨hcg,hdg⟩

#print axioms finite_normal_level_of_two_cocycles
#print axioms right_coset_constant
#print axioms finite_level_simultaneous
end CrossCloseFiniteLevel
