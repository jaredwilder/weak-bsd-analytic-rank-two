import Exact802KernelGoal
/-! Remove the huge histogram from the actual auxiliary L-value prefix.
This equality is about the original Hasse–Weil coefficients, not a sampled
or externally imported array. -/
namespace CrossCloseLattice
open GPT6CMHistogram FearlessSquarefreeAnalytic
open Finset
set_option maxHeartbeats 10000000

theorem norm_cast (xy:ℤ×ℤ) :
    (cmNorm xy:ℤ)=xy.1^2+xy.2^2 :=
  Int.toNat_of_nonneg (by positivity)

theorem norm_in_box (xy:ℤ×ℤ) (m:ℕ) (h:cmNorm xy ≤ m ^ 2) :
    xy∈cmBox m := by
  have hh : xy.1^2+xy.2^2 ≤ (m:ℤ)^2 := by
    rw [←norm_cast]
    exact_mod_cast h
  have h1 : xy.1^2 ≤ (m:ℤ)^2 := by nlinarith [sq_nonneg xy.2]
  have h2 : xy.2^2 ≤ (m:ℤ)^2 := by nlinarith [sq_nonneg xy.1]
  have hm : 0≤(m:ℤ) := by positivity
  simp only [cmBox,mem_product,Finset.mem_Icc]
  constructor <;> constructor <;> nlinarith

theorem box_subset (m n:ℕ) (h:m≤n) : cmBox m ⊆ cmBox n := by
  intro xy hxy
  simp only [cmBox,mem_product,Finset.mem_Icc] at hxy ⊢
  have hh : (m:ℤ)≤n := by exact_mod_cast h
  omega

theorem latticeCoeff_eq_hc (n m:ℕ) (hn:n ≤ m ^ 2) :
    cmLatticeCoeff n m=hc n := by
  by_cases hm:m≤n
  · rw [histogram_spec_matches_hcF]
    exact (E13Cert.hc_eq_hcF n m hm (by nlinarith)).symm
  have he : cmLatticeCoeff n n=hc n := by
    rw [histogram_spec_matches_hcF]
    rfl
  rw [←he]
  unfold cmLatticeCoeff
  symm
  apply Finset.sum_subset (box_subset n m (by omega))
  intro xy hxy hnot
  have hne : cmNorm xy≠n := by
    intro hz
    apply hnot
    apply norm_in_box
    rw [hz,pow_two]
    exact Nat.le_mul_self n
  simp [hne]

theorem actual_coeff_lattice (n m:ℕ) (hn:0<n) (hm:n ≤ m ^ 2) :
    (W 80755).LFunction n =
       FearlessSquarefreeCoeff.χJ 80755 n * cmLatticeCoeff n m := by
  have h := GPT62AuxTwist.coeff_odd_squarefree 80755
    (by decide : Odd 80755) GPT62AuxTwist.squarefree_80755 (by decide) n hn.ne'
  change (W 80755).LFunction n =
    FearlessSquarefreeCoeff.χJ 80755 n * E32Q.LFunction n at h
  rw [h,E32_LFunction_eq_hc,latticeCoeff_eq_hc n m hm]

def weight (xy:ℤ×ℤ) : ℤ :=
  FearlessSquarefreeCoeff.χJ 80755 (cmNorm xy)*cmWeight xy

noncomputable def contribution (q:ℝ) (K:ℕ) (xy:ℤ×ℤ) : ℝ :=
  if 0<cmNorm xy ∧ cmNorm xy≤K then
    (weight xy:ℝ)*q^(cmNorm xy)/(cmNorm xy:ℝ) else 0

theorem prefix_lattice (q:ℝ) (K m:ℕ) (hm:K ≤ m ^ 2) :
    (∑ k∈range K,GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ)) =
      ∑ xy∈cmBox m,contribution q K xy := by
  classical
  calc
    _ = ∑ k∈range K, ∑ xy∈cmBox m,
        if cmNorm xy=k+1 then contribution q K xy else 0 := by
      apply sum_congr rfl
      intro k hk
      have hk' : k+1≤K := by simp at hk; omega
      have hh := actual_coeff_lattice (k+1) m (by omega) (hk'.trans hm)
      unfold GPT62AuxTwist.a
      rw [hh]
      push_cast
      unfold cmLatticeCoeff
      push_cast
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      apply sum_congr rfl
      intro xy hxy
      by_cases he:cmNorm xy=k+1
      · simp [contribution,weight,he,hk']
      · simp [he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro xy hxy
      by_cases hn:0<cmNorm xy ∧ cmNorm xy≤K
      · have hk : cmNorm xy-1∈range K := by simp; omega
        rw [sum_eq_single (cmNorm xy-1)]
        · simp [show cmNorm xy-1+1=cmNorm xy by omega]
        · intro k hk hne
          simp [show cmNorm xy≠k+1 by omega]
        · exact fun h => (h hk).elim
      · simp [contribution,hn]

#print axioms latticeCoeff_eq_hc
#print axioms actual_coeff_lattice
#print axioms prefix_lattice
end CrossCloseLattice
