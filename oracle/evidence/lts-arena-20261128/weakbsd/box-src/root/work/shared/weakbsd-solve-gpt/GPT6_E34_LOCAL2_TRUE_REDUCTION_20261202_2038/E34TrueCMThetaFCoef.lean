import E34TrueCMThetaResidues
import Mathlib
/-!
Full REAL CM THETA-KERNEL F-SIDE for original E34:
χ136-weighted normalized Gaussian lattice coefficient equals
true χ136(k) times the actual E32 theta coefficient hcQ(k).

This works with N=136 even composite, unlike the prime-only
Jacobi family. Its entire content is the genuine finite residue
partition of exact Gaussian lattice points and finite kernel sums.
-/
namespace E34Local2
open FearlessEvenFE E34ManinCertificate Complex
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

noncomputable def trueCMCoeff136 (m:ℕ):ℂ :=
  if m%2=0 then (trueChi136Int (m/2):ℂ)*hcQ (m/2) / ((4*34:ℕ):ℂ) else 0

private theorem true_cFof_blocks (m:ℕ):
 cFof (famS 34) trueCMWeight136 (4*34) m =
   ∑ i∈famS 34, (trueCMWeight136 i:ℂ) *
     ∑' p:blockFiber (4*34) i m,
       ((((p.1.1:ℤ):ℝ)/((4*34:ℕ):ℝ):ℝ):ℂ) := by
  unfold cFof
  refine Finset.sum_congr rfl (fun i hi => ?_)
  obtain ⟨h1,h2⟩ := famS_range 34 i hi
  rw [block_fiber_tsum (4*34) (by decide) i h1 h2 m]

private theorem true_weight_factor (i:ℤ×ℤ) (hi:i∈famS 34)
  (m:ℕ) (hm:m%2=0) :
  (trueCMWeight136 i:ℂ) *
    ∑' p:blockFiber (4*34) i m, ((((p.1.1:ℤ):ℝ)/((4*34:ℕ):ℝ):ℝ):ℂ) =
  (trueChi136Int (m/2):ℂ) *
    ∑' p:blockFiber (4*34) i m, ((((p.1.1:ℤ):ℝ)/((4*34:ℕ):ℝ):ℝ):ℂ) := by
  by_cases hE:IsEmpty (blockFiber (4*34) i m)
  · rw [tsum_empty,mul_zero,mul_zero]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨p⟩ := hE
    have hin : normdN i.1 i.2 := by
      unfold famS at hi
      rw [Finset.mem_filter] at hi
      exact hi.2
    obtain ⟨hp1,hp2,hp3⟩ := p.2
    have hpn := normdN_of_residue 34 p.1.1 p.1.2 i hin hp1 hp2
    have hw := trueCMWeight136_residue p.1.1 p.1.2 hpn
    have h136:(4*34:ℕ)=136 := by norm_num
    simp only [h136] at hp1 hp2
    norm_num at hp1 hp2
    rw [hp1,hp2] at hw
    have hk : p.1.1^2+p.1.2^2 = ((m/2:ℕ):ℤ) := by
      have he:(m:ℤ)=2*((m/2:ℕ):ℤ) := by push_cast;omega
      omega
    rw [hw,hk,trueChi136Z_nat]

/-- Genuine finite θ-series coefficient after regrouping:
for any even composite conductor 136, all actual normalized
Gaussian residues assemble to χ136(k)*a_E32(k)/136.
-/
theorem true_E34_CM_theta_Fourier_coefficient
  (m:ℕ):
  cFof (famS 34) trueCMWeight136 (4*34) m = trueCMCoeff136 m := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [true_cFof_blocks m]
    rw [Finset.sum_congr rfl (fun i hi => true_weight_factor i hi m hm),
      ←Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi =>
        block_tsum_eq_sum 34 (by decide) i hi m hm)]
    rw [residue_partition 34 (by decide) (m/2)
       (fun p => ((((p.1:ℤ):ℝ)/((4*34:ℕ):ℝ):ℝ):ℂ))]
    unfold trueCMCoeff136
    rw [if_pos hm,hcQ_eq_sum]
    rw [mul_div_assoc,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    push_cast
    ring
  · rw [cFof_odd _ _ _ m hm]
    unfold trueCMCoeff136
    rw [if_neg (by omega)]

#print axioms true_E34_CM_theta_Fourier_coefficient
end
end E34Local2
