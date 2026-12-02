import Twist80755Fricke
/-! Close the positive-sign theta kernel via the negative mod-4 phase. -/
namespace GPT62AuxTwist
open FearlessOddFamily FearlessSemiprimeFE Complex ZMod Filter Asymptotics
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem lattice_fiber_neg (K : ℕ) :
    ∑' p : qNorm ⁻¹' {2*K}, ((p.1.2:ℂ)*(Complex.I*Complex.I^(-p.1.2))) = 4*hcQ K := by
  have h := lattice_fiber' K
  rw [fiber_tsum_eq_sum (2*K) (fun p => (p.2:ℂ)*(Complex.I*Complex.I^p.2))] at h
  rw [fiber_tsum_eq_sum (2*K) (fun p => (p.2:ℂ)*(Complex.I*Complex.I^(-p.2)))]
  rw [sum_rot (2*K) (fun p => (-p.1,-p.2)) (fun p => (-p.1,-p.2))
    (fun p => by dsimp only; ring) (fun p => by dsimp only; ring)
    (fun p => by simp) (fun p => by simp)]
  simp only [Int.cast_neg,neg_neg,neg_mul,Finset.sum_neg_distrib]
  rw [h]
  ring

theorem even_coeff_80755 (m : ℕ) (hm : m%2=0) :
    cGof (famS 80755) (famW 80755) (4*80755) m =
      (((2*((4*80755:ℕ):ℝ)^2:ℝ):ℂ))*famH 80755 m := by
  obtain ⟨K,rfl⟩ : ∃ K, m=2*K := ⟨m/2,by omega⟩
  have hpt : ∀ p : qNorm ⁻¹' {2*K}, gTerm (famS 80755) (famW 80755) (4*80755) p =
      (2*(80755:ℂ)*(jacobiSym (K:ℤ) 80755:ℂ))*((p.1.2:ℂ)*(Complex.I*Complex.I^(-p.1.2))) := by
    intro p
    have hq0 : qNorm p.1=2*K := p.2
    have h0 : (0:ℤ) ≤ p.1.1^2+p.1.2^2 := by positivity
    have hq : p.1.1^2+p.1.2^2=2*(K:ℤ) := by
      have := congrArg (fun t:ℕ => (t:ℤ)) hq0
      simp only [qNorm] at this
      rw [Int.toNat_of_nonneg h0] at this; rw [this]; push_cast; ring
    have hev := even_of_norm_even p.1.1 p.1.2 K hq
    have hK : (p.1.1^2+p.1.2^2)/2=(K:ℤ) := by rw [hq]; omega
    rw [gTerm_eq_gaussT,gauss_pointwise_80755 p.1 hev,hK]
    ring
  unfold cGof
  rw [tsum_congr hpt,tsum_mul_left,lattice_fiber_neg]
  unfold famH
  rw [if_pos (by omega),show 2*K/2=K by omega]
  push_cast
  ring

theorem coeff_identity_80755 (m : ℕ) :
    cGof (famS 80755) (famW 80755) (4*80755) m =
      (((2*((4*80755:ℕ):ℝ)^2:ℝ):ℂ))*cFof (famS 80755) (famW 80755) (4*80755) m := by
  rw [show cFof (famS 80755) (famW 80755) (4*80755) m = famH 80755 m from
    FearlessEvenFE.famF_closed_positive 80755 (by decide) m]
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · exact even_coeff_80755 m h
  · rw [odd_coeff 80755 (by decide) m h]
    unfold famH
    rw [if_neg (by omega)]
    ring

theorem kernel_FE_80755 {x:ℝ} (hx:0<x) :
    blockF (famS 80755) (famW 80755) (4*80755) (1/x) =
      (((2*((4*80755:ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS 80755) (famW 80755) (4*80755) ((2*((4*80755:ℕ):ℝ)^2)*x) := by
  exact FearlessEvenFE.fam_kernel_FE_of_coeff 80755 (by decide) coeff_identity_80755 hx

#print axioms lattice_fiber_neg
#print axioms even_coeff_80755
#print axioms coeff_identity_80755
#print axioms kernel_FE_80755
end GPT62AuxTwist
