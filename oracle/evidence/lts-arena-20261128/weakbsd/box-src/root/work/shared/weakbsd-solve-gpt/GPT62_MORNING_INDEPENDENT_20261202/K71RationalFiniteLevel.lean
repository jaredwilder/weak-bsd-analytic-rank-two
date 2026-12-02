import KummerParity
/-! Genuine finite normal rational extension controlling both cocycles
and the quadratic and torsion actions. This is the input to arithmetic
Chebotarev, not a proof of arithmetic Chebotarev. -/
namespace GPT62Morning
open scoped Topology
open Filter groupCohomology CrossCloseSah CrossCloseKrull
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem H71_stabilizer : (H71:Set GQ71)=(MulAction.stabilizer GQ71 w71:Set GQ71) := by
  ext g
  constructor
  · intro h
    exact MulAction.mem_stabilizer_iff.mpr (h QuadraticAlgebra.omega)
  · intro h z
    have hg : g w71=w71 := MulAction.mem_stabilizer_iff.mp h
    rcases z with ⟨a,b⟩
    have hform : algebraMap K71 L71 (⟨a,b⟩:K71) =
        algebraMap ℚ L71 a + algebraMap ℚ L71 b*w71 := by
      rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul]
      change algebraMap K71 L71 (algebraMap ℚ K71 a)+
        algebraMap K71 L71 (algebraMap ℚ K71 b)*w71=_
      rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
    rw [hform,map_add,map_mul,AlgEquiv.commutes,AlgEquiv.commutes,hg]
theorem H71_open : IsOpen (H71:Set GQ71) := by
  rw [H71_stabilizer]
  exact stabilizer_isOpen_of_isIntegral (K:=ℚ) w71

theorem residualQ_open : IsOpen (actionKernel GQ71 VQ71:Set GQ71) := by
  letI : Finite VQ71 := Nat.finite_of_card_ne_zero (by rw [H71_card]; decide)
  have he : (actionKernel GQ71 VQ71:Set GQ71)=
      ⋂ P:VQ71,(MulAction.stabilizer GQ71 P.val:Set GQ71) := by
    ext g
    rw [Set.mem_iInter]
    constructor
    · intro hg P
      exact MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val (hg P))
    · intro hg P
      exact Subtype.ext (MulAction.mem_stabilizer_iff.mp (hg P))
  rw [he]
  exact isOpen_iInter_of_finite (fun P => point_stabilizer_open EQ71 P.val)

theorem rational_finite_level
    (c d:CH71)
    (hc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hd:LocallyConstantMap H71 VQ71 (evalFun d)) :
    ∃ E:IntermediateField ℚ L71,FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      ∀ q:GQ71, q∈E.fixingSubgroup →
        q∈actionKernel GQ71 VQ71 ∧
        ∃ h:q∈H71,evalFun c ⟨q,h⟩=0 ∧ evalFun d ⟨q,h⟩=0 := by
  have ho : (H71:Set GQ71)∈𝓝 (1:GQ71) := H71_open.mem_nhds H71.one_mem
  have hr : (actionKernel GQ71 VQ71:Set GQ71)∈𝓝 (1:GQ71) :=
    residualQ_open.mem_nhds (Subgroup.one_mem _)
  have hcd : {x:H71 | evalFun c x=0 ∧ evalFun d x=0}∈𝓝 (1:H71) := by
    filter_upwards [hc 1,hd 1] with x hx hy
    exact ⟨hx.trans (map_one_of_isCocycle₁ (eval_coc c)),
      hy.trans (map_one_of_isCocycle₁ (eval_coc d))⟩
  have himg : (Subtype.val '' {x:H71 | evalFun c x=0 ∧ evalFun d x=0})∈𝓝 (1:GQ71) := by
    have hh := Filter.image_mem_map (m:=(Subtype.val : H71 → GQ71)) hcd
    have hmap : Filter.map (Subtype.val : H71 → GQ71) (𝓝 (1:H71)) = 𝓝 (1:GQ71) := by
      exact map_nhds_subtype_coe_eq_nhds (p:=fun x:GQ71 => x∈H71) H71.one_mem ho
    rw [hmap] at hh
    exact hh
  have hset : {q:GQ71 | q∈actionKernel GQ71 VQ71 ∧
      ∃ h:q∈H71,evalFun c ⟨q,h⟩=0 ∧ evalFun d ⟨q,h⟩=0}∈𝓝 (1:GQ71) := by
    filter_upwards [hr,himg] with q hq h
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨hq,x.property,hx⟩
  obtain ⟨E,hfin,hnorm,hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ L71 _).mp hset
  exact ⟨E,hfin,hnorm,fun q hq => hsub hq⟩
end
#print axioms H71_open
#print axioms residualQ_open
#print axioms rational_finite_level
end GPT62Morning
