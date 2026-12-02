import E32GaussianEtaSign
import FearlessEvenFamily
import Mathlib
/-!
Direct exact actual E32 lattice→product-of-signed-one-dimensional
Jacobi theta factors. This proves ALL coefficient indices n, not
finite numerical fitting. The remaining analytic Jacobi product
identity which matches eta(4z)^2eta(8z)^2 is named separately.
-/
namespace E32EtaBridge
open FearlessEvenFE
set_option maxHeartbeats 1500000

private def grid (n:ℕ) : Finset (ℤ×ℤ) :=
  Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

private def oddEvenFiber (n:ℕ) : Finset (ℤ×ℤ) :=
  (grid n).filter (fun p=>
    p.1^2+p.2^2=(n:ℤ) ∧ p.1%2=1 ∧ p.2%2=0)

/-- Genuine actual E32 CM coefficient is a normalized orientation
selection from all odd-even Gaussian lattice solutions of norm n. -/
theorem true_hcE_eq_fiber_filtered (n:ℕ) :
  FearlessEvenFE.hcE n =
   ∑p∈oddEvenFiber n, if normdN p.1 p.2 then p.1 else 0 := by
  unfold FearlessEvenFE.hcE oddEvenFiber grid
  rw [←Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  simp only [normdN]
  tauto

private def flipX : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun p := (-p.1,p.2)
  invFun p := (-p.1,p.2)
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp

private theorem fiber_flipX (n:ℕ) (p:ℤ×ℤ):
  flipX p∈oddEvenFiber n ↔ p∈oddEvenFiber n := by
  unfold oddEvenFiber grid
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  change ((-(n:ℤ)≤-p.1 ∧ -p.1≤n) ∧
          (-(n:ℤ)≤p.2 ∧ p.2≤n)) ∧
       ((-p.1)^2+p.2^2=(n:ℤ) ∧ (-p.1)%2=1 ∧ p.2%2=0) ↔
       ((-(n:ℤ)≤p.1 ∧ p.1≤n) ∧
          (-(n:ℤ)≤p.2 ∧ p.2≤n)) ∧
       (p.1^2+p.2^2=(n:ℤ) ∧ p.1%2=1 ∧ p.2%2=0)
  have he:(-p.1)^2=p.1^2 := by ring
  rw [he]
  omega

private theorem sum_flipX (n:ℕ) (f:(ℤ×ℤ)→ℤ):
 ∑p∈oddEvenFiber n, f (flipX p) = ∑p∈oddEvenFiber n, f p := by
  exact Finset.sum_equiv flipX
    (fun p=> (fiber_flipX n p).symm)
    (fun _ _=>rfl)

/-- Fully exact true all-index E32 CM theta coefficient:
2*a_E32(n) is the double sum of signed alternating Gaussian
lattice terms. The two signs are (-1)^j(-1)^k when
X=2j+1, Y=2k. This is the precise Jacobi-product bridge.
-/
theorem true_E32_cm_coefficient_eq_signed_two_theta_product (n:ℕ):
  2*FearlessEvenFE.hcE n =
    ∑p∈oddEvenFiber n, p.1*true_theta_sign p.1 p.2 := by
  let f:(ℤ×ℤ)→ℤ := fun p=>if normdN p.1 p.2 then p.1 else 0
  have hf: FearlessEvenFE.hcE n = ∑p∈oddEvenFiber n, f p :=
    true_hcE_eq_fiber_filtered n
  calc
   2*FearlessEvenFE.hcE n =
       ∑p∈oddEvenFiber n, (f p + f (flipX p)) := by
       rw [hf,Finset.sum_add_distrib,sum_flipX]
       ring
   _ = ∑p∈oddEvenFiber n, p.1*true_theta_sign p.1 p.2 := by
       apply Finset.sum_congr rfl
       intro p hp
       have hmem := (Finset.mem_filter.mp hp).2
       obtain ⟨_, hx,hy⟩:=hmem
       exact true_E32_odd_even_theta_pair p.1 p.2 hx hy

#print axioms true_hcE_eq_fiber_filtered
#print axioms fiber_flipX
#print axioms true_E32_cm_coefficient_eq_signed_two_theta_product
end E32EtaBridge
