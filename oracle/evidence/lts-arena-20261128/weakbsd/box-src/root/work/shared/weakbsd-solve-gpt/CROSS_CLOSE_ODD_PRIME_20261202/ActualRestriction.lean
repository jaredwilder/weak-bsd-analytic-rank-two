import ScalarTransport
import SahRestriction
/-! Genuine restriction detection on the kernel of the residual action.
The scalar -I is proved, not assumed, for the j=1728 three-torsion
representation over every characteristic-zero field lacking sqrt(3). -/
namespace CrossCloseSah
open groupCohomology
variable {F G M : Type} [Field F] [Group G] [AddCommGroup M] [Module F M]
    [DistribMulAction G M] [SMulCommClass G F M]

def actionKernel (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    Subgroup G where
  carrier := {g | ∀ t : M, g • t=t}
  one_mem' := by intro t; simp
  mul_mem' := by intro g h hg hh t; rw [mul_smul,hh t,hg t]
  inv_mem' := by
    intro g hg t
    have he := hg t
    calc
      g⁻¹ • t = g⁻¹ • (g • t) := congrArg (fun x : M => g⁻¹ • x) he.symm
      _ = t := inv_smul_smul g t

theorem scalar_central_mod_kernel (z : G) (hz : ∀ t : M, z • t= -t) (g : G) :
    (g*z)⁻¹*(z*g) ∈ actionKernel G M := by
  intro t
  have hh : (z*g) • t=(g*z) • t := by simp [mul_smul,hz,smul_neg]
  rw [mul_smul,hh,inv_smul_smul]

theorem nonzero_detected_actual_kernel (h2 : (2:F)≠0) (z : G)
    (hz : ∀ t : M, z • t= -t)
    (c : cocycles₁ (Rep.ofDistribMulAction F G M))
    (hn : H1π (Rep.ofDistribMulAction F G M) c≠0) :
    ∃ n ∈ actionKernel G M, (c : G → M) n≠0 :=
  H1_nonzero_detected_on_subgroup h2 (actionKernel G M) z hz
    (scalar_central_mod_kernel z hz) c hn

/-- Two nonzero global classes admit simultaneous nonzero evaluations on
the actual action kernel: two proper subgroup kernels cannot cover it. -/
theorem simultaneous_detection_actual_kernel (h2 : (2:F)≠0) (z : G)
    (hz : ∀ t : M, z • t= -t)
    (c d : cocycles₁ (Rep.ofDistribMulAction F G M))
    (hc : H1π (Rep.ofDistribMulAction F G M) c≠0)
    (hd : H1π (Rep.ofDistribMulAction F G M) d≠0) :
    ∃ n ∈ actionKernel G M, (c : G → M) n≠0 ∧ (d : G → M) n≠0 := by
  obtain ⟨n,hn,hcn⟩ := nonzero_detected_actual_kernel h2 z hz c hc
  obtain ⟨m,hm,hdm⟩ := nonzero_detected_actual_kernel h2 z hz d hd
  by_cases hdn : (d : G → M) n=0
  · by_cases hcm : (c : G → M) m=0
    · have hcc : IsCocycle₁ (G:=G) (A:=M) (c : G → M) :=
        isCocycle₁_of_mem_cocycles₁ (k:=F) (A:=M) _ c.property
      have hdd : IsCocycle₁ (G:=G) (A:=M) (d : G → M) :=
        isCocycle₁_of_mem_cocycles₁ (k:=F) (A:=M) _ d.property
      refine ⟨n*m,(actionKernel G M).mul_mem hn hm,?_,?_⟩
      · let cf : G → M := c
        change cf (n*m) ≠ 0
        change IsCocycle₁ cf at hcc
        change cf m=0 at hcm
        rw [hcc n m,hcm,smul_zero,zero_add]
        exact hcn
      · let df : G → M := d
        change df (n*m) ≠ 0
        change IsCocycle₁ df at hdd
        change df n=0 at hdn
        rw [hdd n m,hdn,add_zero,(show ∀ t : M, n • t=t from hn)]
        exact hdm
    · exact ⟨m,hm,hcm,hdm⟩
  · exact ⟨n,hn,hcn,hdn⟩

#print axioms scalar_central_mod_kernel
#print axioms nonzero_detected_actual_kernel
#print axioms simultaneous_detection_actual_kernel
end CrossCloseSah

namespace CrossCloseOdd
open groupCohomology WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseSah
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [DecidableEq k] [DecidableEq L] [IsAlgClosed L]
variable (b : k)

theorem true_three_torsion_simultaneous (hb : b≠0) (h3 : ¬IsSquare (3:k))
    (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) (L ≃ₐ[k] L) (T3 (L:=L) b)))
    (hc : H1π _ c≠0) (hd : H1π _ d≠0) :
    ∃ n ∈ actionKernel (L ≃ₐ[k] L) (T3 (L:=L) b),
      (c : (L ≃ₐ[k] L) → T3 (L:=L) b) n≠0 ∧
      (d : (L ≃ₐ[k] L) → T3 (L:=L) b) n≠0 := by
  obtain ⟨z,hz⟩ := actual_scalar_minus_one (L:=L) b hb h3
  exact simultaneous_detection_actual_kernel (by decide : (2:ZMod 3)≠0) z hz c d hc hd

#print axioms true_three_torsion_simultaneous
end CrossCloseOdd
