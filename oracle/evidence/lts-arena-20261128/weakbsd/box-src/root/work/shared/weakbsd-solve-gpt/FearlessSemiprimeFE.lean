import FearlessSemiprimeNorm
import FearlessSquarefreeSeries
namespace FearlessSemiprimeFE
open FearlessOddFamily FearlessSemiprimeNorm Complex ZMod Filter Asymptotics
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem fiber_pair (n : ℕ) [NeZero n] (hn : n % 8 = 5) (x y : ZMod n) :
    (famS n).filter (fun i => ((i.1 : ZMod n), (i.2 : ZMod n)) = (x, y)) =
      {(Llift n x 1, Llift n y 0), (Llift n x 3, Llift n y 2)} := by
  have hn4 : n % 4 = 1 := by omega
  ext ⟨X, Y⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  unfold famS
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  simp only [Prod.mk.injEq]
  unfold normdN
  constructor
  · rintro ⟨⟨⟨⟨hX0, hX1⟩, hY0, hY1⟩, ha, hb, hc⟩, hx, hy⟩
    rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with h | h
    · left
      exact ⟨lift_eq n hn4 x 1 X hX0 hX1 hx (by omega), lift_eq n hn4 y 0 Y hY0 hY1 hy (by omega)⟩
    · right
      exact ⟨lift_eq n hn4 x 3 X hX0 hX1 hx (by omega), lift_eq n hn4 y 2 Y hY0 hY1 hy (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have m1 := Llift_mod4 n hn4 x 1
      have m2 := Llift_mod4 n hn4 y 0
      exact ⟨⟨⟨Llift_range n x 1, Llift_range n y 0⟩, by omega, by omega, by omega⟩,
        Llift_cast n x 1, Llift_cast n y 0⟩
    · have m1 := Llift_mod4 n hn4 x 3
      have m2 := Llift_mod4 n hn4 y 2
      exact ⟨⟨⟨Llift_range n x 3, Llift_range n y 2⟩, by omega, by omega, by omega⟩,
        Llift_cast n x 3, Llift_cast n y 2⟩

theorem crt_reindex (n : ℕ) [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
    (G : ZMod n → ZMod n → ℂ) :
    ∑ i ∈ famS n, Complex.exp (2 * Real.pi * Complex.I * ((i.2 * j + i.1 * k : ℤ) : ℂ) / 4) *
      G (i.1 : ZMod n) (i.2 : ZMod n) =
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4)) *
      ∑ x : ZMod n, ∑ y : ZMod n, G x y := by
  have hn4 : n % 4 = 1 := by omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ℤ × ℤ => ((i.1 : ZMod n), (i.2 : ZMod n)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hne : (Llift n x 1, Llift n y 0) ≠ (Llift n x 3, Llift n y 2) := by
    intro h
    have h1 := congrArg (fun p : ℤ × ℤ => p.1 % 4) h
    simp only [Llift_mod4 n hn4] at h1
    norm_num at h1
  rw [fiber_pair n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf

theorem odd_zero (n : ℕ) (hn : 0 < n) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  have hn0 := hn
  unfold gTerm
  refine Finset.sum_involution (fun i _ => shiftN n i) (fun i hi => ?_) (fun i hi _ => shiftN_ne n hn0 i hi)
    (fun i hi => shiftN_mem n hn0 i hi) (fun i hi => shiftN_invol n i hi)
  rw [famW_shift n hn0 i hi, gphase_shift n hn0 i hi jk hodd]
  ring

/-- **famG_odd, CLEAN route**: odd-m G coefficients vanish. -/
theorem odd_coeff (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => odd_zero n hn jk ?_)
  have h0 : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
  have hq' : jk.1 ^ 2 + jk.2 ^ 2 = (m : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hq
    simp only [qNorm] at this
    rw [Int.toNat_of_nonneg h0] at this; exact this
  have : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 1 := by rw [hq']; omega
  have e : (jk.1 + jk.2) % 2 = (jk.1 ^ 2 + jk.2 ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (jk.1 ^ 2), pow_two, pow_two, Int.mul_emod jk.1, Int.mul_emod jk.2]
    rcases Int.emod_two_eq_zero_or_one jk.1 with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one jk.2 with h2 | h2 <;>
      simp [h1, h2]
  rw [e]; exact this

/-- **THE FAMILY KERNEL FE v4** (every prime n ≡ 5 mod 8): F side CLEAN, G-odd CLEAN; OPEN only at famG_even. -/
theorem even_coeff (n : ℕ) (hn : 0 < n)
    (hA : ∀ jk : ℤ × ℤ, (jk.1 + jk.2) % 2 = 0 → gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2)
    (hB : ∀ K : ℕ, ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) =
      -4 * hcQ K)
    (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  obtain ⟨K, rfl⟩ : ∃ K, m = 2 * K := ⟨m / 2, by omega⟩
  have hpt : ∀ p : qNorm ⁻¹' {2 * K}, gTerm (famS n) (famW n) (4 * n) p =
      (2 * (n : ℂ) * (jacobiSym (K : ℤ) n : ℂ)) * ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) := by
    intro p
    have hq0 : qNorm p.1 = 2 * K := p.2
    have h0 : (0 : ℤ) ≤ p.1.1 ^ 2 + p.1.2 ^ 2 := by positivity
    have hq : p.1.1 ^ 2 + p.1.2 ^ 2 = 2 * (K : ℤ) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hq0
      simp only [qNorm] at this
      rw [Int.toNat_of_nonneg h0] at this; rw [this]; push_cast; ring
    have hev := even_of_norm_even p.1.1 p.1.2 K hq
    have hK : (p.1.1 ^ 2 + p.1.2 ^ 2) / 2 = (K : ℤ) := by rw [hq]; omega
    rw [gTerm_eq_gaussT, hA p.1 hev, hK]
    ring
  unfold cGof
  rw [tsum_congr hpt, tsum_mul_left, hB K]
  unfold famH
  rw [if_pos (by omega), show 2 * K / 2 = K by omega]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

theorem coeff_split (n : ℕ) (hn : 0 < n) (m : ℕ)
    (hodd : m % 2 = 1 → cGof (famS n) (famW n) (4 * n) m = 0)
    (heven : m % 2 = 0 → cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact heven h
  · rw [hodd h]; unfold famH; rw [if_neg (by omega)]; ring


theorem phase_split_general (n : ℕ) [NeZero n] (d : ℤ) (hd : 4*d=1-(n:ℤ)) (X Y j k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y : ℝ) / (4 * n : ℕ)) * j) *
      Complex.exp (2 * Real.pi * Complex.I * ((X : ℝ) / (4 * n : ℕ)) * k) =
    Complex.exp (2 * Real.pi * Complex.I * ((Y * j + X * k : ℤ) : ℂ) / 4) *
      (ZMod.stdAddChar (N := n) ((d : ZMod n) * (k : ZMod n) * (X : ZMod n) +
        (d : ZMod n) * (j : ZMod n) * (Y : ZMod n)) : ℂ) := by
  rw [show (d : ZMod n) * (k : ZMod n) * (X : ZMod n) + (d : ZMod n) * (j : ZMod n) * (Y : ZMod n) =
    (((Y*j+X*k)*d:ℤ):ZMod n) by push_cast; ring, stdAddChar_int,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hdC : (d:ℂ) = (1-n)/4 := by
    have := congrArg (fun z : ℤ => (z:ℂ)) hd
    push_cast at this
    linear_combination this / 4
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  push_cast
  rw [hdC]
  field_simp
  ring

theorem chi_weight (n : ℕ) [NeZero n] (i : ℤ × ℤ) (hi : i ∈ famS n) :
    famW n i = chi n ((i.1:ZMod n)^2+(i.2:ZMod n)^2) := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  unfold famW
  rw [if_pos hin,← chi_int n (i.1^2+i.2^2)]
  push_cast
  rfl

theorem crt_split_general (n : ℕ) [NeZero n] (hn : n%8=5) (d : ℤ) (hd : 4*d=1-(n:ℤ))
    (jk : ℤ × ℤ) (hev : (jk.1+jk.2)%2=0) :
    gaussT (famS n) (famW n) (4*n) jk = 2*Complex.I^jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (chi n (x^2+y^2):ℂ) *
        ZMod.stdAddChar (N := n) ((d:ZMod n)*(jk.2:ZMod n)*x+(d:ZMod n)*(jk.1:ZMod n)*y) := by
  have hpt : ∀ i ∈ famS n, (famW n i:ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2 * jk.1 + i.1 * jk.2 : ℤ) : ℂ) / 4) *
        ((chi n ((i.1:ZMod n)^2+(i.2:ZMod n)^2):ℂ) *
          ZMod.stdAddChar (N := n) ((d:ZMod n)*(jk.2:ZMod n)*(i.1:ZMod n)+(d:ZMod n)*(jk.1:ZMod n)*(i.2:ZMod n))) := by
    intro i hi
    rw [chi_weight n i hi,phase_split_general n d hd i.1 i.2 jk.1 jk.2]
    ring
  unfold gaussT
  rw [Finset.sum_congr rfl hpt,crt_reindex n hn jk.1 jk.2
    (fun x y => (chi n (x^2+y^2):ℂ) * ZMod.stdAddChar (N := n)
      ((d:ZMod n)*(jk.2:ZMod n)*x+(d:ZMod n)*(jk.1:ZMod n)*y)),mod4_value jk.1 jk.2 hev]

theorem chi_mul (n : ℕ) [NeZero n] (x y : ZMod n) : chi n (x*y)=chi n x*chi n y := by
  have hx : x = ((x.val:ℤ):ZMod n) := by simp
  have hy : y = ((y.val:ℤ):ZMod n) := by simp
  rw [hx,hy,← Int.cast_mul,chi_int,chi_int,chi_int,jacobiSym.mul_left]

theorem chi_d_sq (n : ℕ) [NeZero n] (d : ℤ) (hd : 4*d=1-(n:ℤ)) : chi n ((d:ZMod n)^2)=1 := by
  have h : (4:ZMod n)*(d:ZMod n)=1 := by
    have := congrArg (fun z : ℤ => (z:ZMod n)) hd
    push_cast at this
    simpa using this
  have hc : chi n ((4:ZMod n)*(d:ZMod n))=1 := by
    rw [h,← Int.cast_one,chi_int,jacobiSym.one_left]
  rw [chi_mul] at hc
  have hval : chi n (d:ZMod n) = 1 ∨ chi n (d:ZMod n) = -1 := by
    rcases jacobiSym.trichotomy (d:ℤ) n with h0|h1|h2
    · rw [chi_int,h0,mul_zero] at hc
      contradiction
    · exact Or.inl (by rw [chi_int]; exact h1)
    · exact Or.inr (by rw [chi_int]; exact h2)
  rw [pow_two,chi_mul]
  rcases hval with h|h <;> rw [h] <;> norm_num

#print axioms crt_split_general
#print axioms chi_d_sq

theorem gauss_pointwise (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [NeZero p] [NeZero q] [NeZero (p*q)]
    (hp4 : p%4=1) (hq4 : q%4=1) (hcop : p.Coprime q)
    (hn : (p*q)%8=5) (jk : ℤ × ℤ) (hev : (jk.1+jk.2)%2=0) :
    gaussT (famS (p*q)) (famW (p*q)) (4*(p*q)) jk =
      -(2*((p*q:ℕ):ℂ)) * (jacobiSym ((jk.1^2+jk.2^2)/2) (p*q):ℂ) * Complex.I^jk.2 := by
  let n := p*q
  have hn4 : n%4=1 := by omega
  obtain ⟨d,hd⟩ : ∃ d:ℤ, 4*d=1-(n:ℤ) := ⟨(1-(n:ℤ))/4,by omega⟩
  change gaussT (famS n) (famW n) (4*n) jk = _
  rw [crt_split_general n hn d hd jk hev]
  have hsum := norm_sum_semiprime p q hp4 hq4 hcop ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar (p*q))
    ((d:ZMod n)*(jk.2:ZMod n)) ((d:ZMod n)*(jk.1:ZMod n))
  rw [hsum]
  have harg : ((d:ZMod n)*(jk.2:ZMod n))^2+((d:ZMod n)*(jk.1:ZMod n))^2 =
      (d:ZMod n)^2 * ((jk.1^2+jk.2^2:ℤ):ZMod n) := by push_cast; ring
  rw [harg,chi_mul,chi_d_sq n d hd,one_mul,chi_int]
  have hs : (jk.1^2+jk.2^2)%2=0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1^2+jk.2^2=2*((jk.1^2+jk.2^2)/2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have h2n : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight n]
    simp [show n%2=1 by omega,show n%8=5 from hn]
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left,h2n]
  push_cast
  ring

theorem kernel_FE (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [NeZero p] [NeZero q] [NeZero (p*q)] (hp4:p%4=1) (hq4:q%4=1)
    (hcop:p.Coprime q) (hn:(p*q)%8=5) {x:ℝ} (hx:0<x) :
    blockF (famS (p*q)) (famW (p*q)) (4*(p*q)) (1/x) =
      -(((2*((4*(p*q):ℕ):ℝ)^2:ℝ):ℂ)*(x:ℂ)^2) *
        blockF (famS (p*q)) (famW (p*q)) (4*(p*q)) ((2*((4*(p*q):ℕ):ℝ)^2)*x) := by
  have hp : 0 < p*q := NeZero.pos _
  apply fam_kernel_FE_of_coeff (p*q) hp _ hx
  intro m
  rw [coeff_split (p*q) hp m (odd_coeff (p*q) hp m)
    (even_coeff (p*q) hp (fun jk h => gauss_pointwise p q hp4 hq4 hcop hn jk h) lattice_fiber' m)]
  rw [show cFof (famS (p*q)) (famW (p*q)) (4*(p*q)) m = famH (p*q) m from
    FearlessEvenFE.famF_closed_positive (p*q) hp m]

#print axioms gauss_pointwise
#print axioms kernel_FE
end FearlessSemiprimeFE
