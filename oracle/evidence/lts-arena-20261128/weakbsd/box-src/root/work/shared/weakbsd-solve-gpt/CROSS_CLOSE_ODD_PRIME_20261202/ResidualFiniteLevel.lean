import FiniteLevel
/-! Full finite level on which both cocycles and the actual residual
action are trivial. Thus the detected coset has constant nonzero
evaluations and trivial residual action throughout. -/
namespace CrossCloseFiniteLevel
open scoped Topology Pointwise
open Filter groupCohomology CrossCloseKrull CrossCloseSah CrossCloseKummerFp CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [Algebra.IsIntegral k L]
  [DecidableEq k] [DecidableEq L] [IsAlgClosed L]
variable (b : k)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem residual_kernel_open (hb : b≠0) :
    IsOpen (actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) : Set (L ≃ₐ[k] L)) := by
  haveI : Finite (T3 (L:=L) b) :=
    Nat.finite_of_card_ne_zero (by rw [base_torsion_card b hb]; decide)
  have he : (actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) : Set (L ≃ₐ[k] L)) =
      ⋂ t : T3 (L:=L) b, (MulAction.stabilizer (L ≃ₐ[k] L) t.val : Set (L ≃ₐ[k] L)) := by
    ext g
    rw [Set.mem_iInter]
    constructor
    · intro hg t
      exact MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val (hg t))
    · intro hg t
      exact Subtype.ext (MulAction.mem_stabilizer_iff.mp (hg t))
  rw [he]
  exact isOpen_iInter_of_finite (fun t => point_stabilizer_open _ t.val)

theorem finite_normal_level_with_residual
    (hb : b≠0)
    (c d : (L ≃ₐ[k] L) → T3 (L:=L) b)
    (hc : IsCocycle₁ c) (hd : IsCocycle₁ d)
    (hcc : LocallyConstantMap _ _ c) (hdd : LocallyConstantMap _ _ d) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧ Normal k E ∧
      ∀ n : L ≃ₐ[k] L, n ∈ E.fixingSubgroup →
        n ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) ∧ c n=0 ∧ d n=0 := by
  have hk := (residual_kernel_open (L:=L) b hb).mem_nhds
    (show (1:L ≃ₐ[k] L) ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) from Subgroup.one_mem _)
  have hc1 : c 1=0 := map_one_of_isCocycle₁ hc
  have hd1 : d 1=0 := map_one_of_isCocycle₁ hd
  have he : {n : L ≃ₐ[k] L | n ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) ∧
      c n=0 ∧ d n=0} ∈ 𝓝 (1 : L ≃ₐ[k] L) := by
    filter_upwards [hk,hcc 1,hdd 1] with n hn hcn hdn
    exact ⟨hn,hcn.trans hc1,hdn.trans hd1⟩
  obtain ⟨E,hfin,hnorm,hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal k L _).mp he
  exact ⟨E,hfin,hnorm,fun n hn => hsub hn⟩

theorem simultaneous_finite_residual_coset
    (hb : b≠0) (h3 : ¬IsSquare (3:k))
    (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) (L ≃ₐ[k] L) (T3 (L:=L) b)))
    (hc : H1π _ c≠0) (hd : H1π _ d≠0)
    (hcc : LocallyConstantMap _ _ (c : (L ≃ₐ[k] L) → T3 (L:=L) b))
    (hdd : LocallyConstantMap _ _ (d : (L ≃ₐ[k] L) → T3 (L:=L) b)) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧ Normal k E ∧
      ∃ g : L ≃ₐ[k] L, ∀ n ∈ E.fixingSubgroup,
        g*n ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b) ∧
          (c : (L ≃ₐ[k] L) → T3 (L:=L) b) (g*n)≠0 ∧
          (d : (L ≃ₐ[k] L) → T3 (L:=L) b) (g*n)≠0 := by
  let cf : (L ≃ₐ[k] L) → T3 (L:=L) b := c
  let df : (L ≃ₐ[k] L) → T3 (L:=L) b := d
  have hC : IsCocycle₁ cf := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  have hD : IsCocycle₁ df := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ d.property
  obtain ⟨E,hfin,hnorm,hzero⟩ := finite_normal_level_with_residual b hb cf df hC hD hcc hdd
  obtain ⟨g,hg,hcg,hdg⟩ := true_three_torsion_simultaneous b hb h3 c d hc hd
  refine ⟨E,hfin,hnorm,g,fun n hn => ⟨Subgroup.mul_mem _ hg (hzero n hn).1,?_⟩⟩
  change cf (g*n)≠0 ∧ df (g*n)≠0
  rw [right_coset_constant b cf hC E (fun n hn => (hzero n hn).2.1) g n hn,
    right_coset_constant b df hD E (fun n hn => (hzero n hn).2.2) g n hn]
  exact ⟨hcg,hdg⟩

#print axioms residual_kernel_open
#print axioms finite_normal_level_with_residual
#print axioms simultaneous_finite_residual_coset
end CrossCloseFiniteLevel
