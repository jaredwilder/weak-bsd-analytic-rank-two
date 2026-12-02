
/- /solve#3 step 14: GAP B (lattice_fiber) attacked for real: halve the norm-2K fiber onto the norm-K fiber,
then each rotation orbit {p, ip, -p, -ip} carries exactly one normalized point and sums to -4X (K odd);
for K even the fiber cancels under p ↦ -p and no point is normalized. -/
def Fset (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = M)

theorem mem_Fset (M : ℕ) (p : ℤ × ℤ) : p ∈ Fset M ↔ p.1 ^ 2 + p.2 ^ 2 = M := by
  unfold Fset
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨?_, hp⟩
    have a1 : |p.1| ≤ (M : ℤ) := by nlinarith [sq_abs p.1, abs_nonneg p.1, Int.le_self_sq |p.1|, sq_nonneg p.2]
    have a2 : |p.2| ≤ (M : ℤ) := by nlinarith [sq_abs p.2, abs_nonneg p.2, Int.le_self_sq |p.2|, sq_nonneg p.1]
    rw [abs_le] at a1 a2
    exact ⟨⟨a1.1, a1.2⟩, ⟨a2.1, a2.2⟩⟩

theorem fiber_tsum_eq_sum (M : ℕ) (f : ℤ × ℤ → ℂ) : ∑' p : qNorm ⁻¹' {M}, f p = ∑ p ∈ Fset M, f p := by
  let e : (qNorm ⁻¹' {M} : Set (ℤ × ℤ)) ≃ (Fset M : Set (ℤ × ℤ)) :=
    Equiv.subtypeEquivRight (fun p => by
      rw [Finset.mem_coe, mem_Fset, Set.mem_preimage, Set.mem_singleton_iff]
      unfold qNorm
      have h0 : (0 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      constructor
      · intro h
        have := Int.toNat_of_nonneg h0
        rw [h] at this
        exact this.symm
      · intro h
        rw [h]
        simp)
  rw [← e.symm.tsum_eq]
  exact Finset.tsum_subtype (Fset M) f

theorem par_sq (a b : ℤ) : (a + b) % 2 = (a ^ 2 + b ^ 2) % 2 := by
  rw [Int.add_emod, Int.add_emod (a ^ 2), pow_two, pow_two, Int.mul_emod a, Int.mul_emod b]
  rcases Int.emod_two_eq_zero_or_one a with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one b with h2 | h2 <;>
    simp [h1, h2]

theorem halve_sum (K : ℕ) (f : ℤ → ℂ) : ∑ p ∈ Fset (2 * K), f p.2 = ∑ q ∈ Fset K, f (q.1 + q.2) := by
  symm
  refine Finset.sum_nbij' (fun q => (q.1 - q.2, q.1 + q.2)) (fun p => ((p.1 + p.2) / 2, (p.2 - p.1) / 2))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, mem_Fset] at hq ⊢
    push_cast
    linear_combination 2 * hq
  · intro p hp
    simp only [Finset.mem_coe, mem_Fset] at hp ⊢
    have hp' : p.1 ^ 2 + p.2 ^ 2 = 2 * (K : ℤ) := by rw [hp]; push_cast; ring
    have hev : (p.1 + p.2) % 2 = 0 := by rw [par_sq, hp']; omega
    obtain ⟨u, hu⟩ : ∃ u, p.1 + p.2 = 2 * u := ⟨(p.1 + p.2) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, p.2 - p.1 = 2 * v := ⟨(p.2 - p.1) / 2, by omega⟩
    rw [show (p.1 + p.2) / 2 = u by omega, show (p.2 - p.1) / 2 = v by omega]
    have hj : p.1 = u - v := by omega
    have hk : p.2 = u + v := by omega
    rw [hj, hk] at hp'
    have h2 : 2 * (u ^ 2 + v ^ 2) = 2 * (K : ℤ) := by linear_combination hp'
    linarith
  · intro q _
    simp only
    ext
    · show (q.1 - q.2 + (q.1 + q.2)) / 2 = q.1
      omega
    · show (q.1 + q.2 - (q.1 - q.2)) / 2 = q.2
      omega
  · intro p hp
    simp only [Finset.mem_coe, mem_Fset] at hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 = 2 * (K : ℤ) := by rw [hp]; push_cast; ring
    have hev : (p.1 + p.2) % 2 = 0 := by rw [par_sq, hp']; omega
    ext
    · show (p.1 + p.2) / 2 - (p.2 - p.1) / 2 = p.1
      omega
    · show (p.1 + p.2) / 2 + (p.2 - p.1) / 2 = p.2
      omega
  · intro q _
    rfl

open Complex in
noncomputable def f0 (s : ℤ) : ℂ := (s : ℂ) * (I * I ^ s)

theorem Ipow_mod4 (s : ℤ) : Complex.I ^ s = Complex.I ^ (s % 4) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod s 4]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show Complex.I ^ (4 : ℤ) = 1 by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_pow_four],
    one_zpow, one_mul]

theorem f0_one (s : ℤ) (h : s % 4 = 1) : f0 s = -s := by
  unfold f0
  rw [Ipow_mod4, h, zpow_one, Complex.I_mul_I]
  ring

theorem f0_three (s : ℤ) (h : s % 4 = 3) : f0 s = s := by
  unfold f0
  rw [Ipow_mod4, h, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
    show Complex.I * Complex.I ^ 3 = Complex.I ^ 4 by ring, Complex.I_pow_four]
  ring

theorem f0_neg_even (s : ℤ) (h : s % 2 = 0) : f0 (-s) = -f0 s := by
  unfold f0
  rw [Ipow_mod4 (-s), Ipow_mod4 s, show (-s) % 4 = s % 4 by omega]
  push_cast
  ring

noncomputable def indN (a b : ℤ) : ℂ := if normdN a b then 1 else 0

theorem normd_rot_one (a b : ℤ) (h : (a + b) % 2 = 1) :
    indN a b + indN (-b) a + indN (-a) (-b) + indN b (-a) = 1 := by
  by_cases h1 : normdN a b <;> by_cases h2 : normdN (-b) a <;> by_cases h3 : normdN (-a) (-b) <;>
    by_cases h4 : normdN b (-a) <;> simp only [indN, h1, h2, h3, h4, ↓reduceIte] <;>
    (try norm_num) <;> (exfalso; unfold normdN at h1 h2 h3 h4; omega)

theorem sum_rot (M : ℕ) (R Ri : ℤ × ℤ → ℤ × ℤ)
    (hR : ∀ p, (R p).1 ^ 2 + (R p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2)
    (hRi : ∀ p, (Ri p).1 ^ 2 + (Ri p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2)
    (h1 : ∀ p, Ri (R p) = p) (h2 : ∀ p, R (Ri p) = p) (φ : ℤ × ℤ → ℂ) :
    ∑ p ∈ Fset M, φ p = ∑ q ∈ Fset M, φ (Ri q) := by
  refine Finset.sum_nbij' R Ri ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_coe, mem_Fset] at hp ⊢; rw [hR]; exact hp
  · intro p hp; simp only [Finset.mem_coe, mem_Fset] at hp ⊢; rw [hRi]; exact hp
  · intro p _; exact h1 p
  · intro p _; exact h2 p
  · intro p _; rw [h1]

theorem rot_sum_odd (K : ℕ) (hK : K % 2 = 1) :
    ∑ p ∈ Fset K, f0 (p.1 + p.2) = -4 * ∑ p ∈ Gset K, ((p.1 : ℤ) : ℂ) := by
  have hind : ∀ p ∈ Fset K, f0 (p.1 + p.2) = indN p.1 p.2 * f0 (p.1 + p.2) + indN (-p.2) p.1 * f0 (p.1 + p.2) +
      indN (-p.1) (-p.2) * f0 (p.1 + p.2) + indN p.2 (-p.1) * f0 (p.1 + p.2) := by
    intro p hp
    rw [mem_Fset] at hp
    have hodd : (p.1 + p.2) % 2 = 1 := by rw [par_sq, hp]; omega
    rw [← add_mul, ← add_mul, ← add_mul, normd_rot_one _ _ hodd, one_mul]
  have e1 : ∑ p ∈ Fset K, indN (-p.2) p.1 * f0 (p.1 + p.2) = ∑ q ∈ Fset K, indN q.1 q.2 * f0 (-q.1 + q.2) := by
    rw [sum_rot K (fun p => (-p.2, p.1)) (fun q => (q.2, -q.1)) (fun p => by dsimp only; ring)
      (fun p => by dsimp only; ring) (fun p => by simp) (fun p => by simp)
      (fun p => indN (-p.2) p.1 * f0 (p.1 + p.2))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [neg_neg, add_comm]
  have e2 : ∑ p ∈ Fset K, indN (-p.1) (-p.2) * f0 (p.1 + p.2) =
      ∑ q ∈ Fset K, indN q.1 q.2 * f0 (-q.1 + -q.2) := by
    rw [sum_rot K (fun p => (-p.1, -p.2)) (fun q => (-q.1, -q.2)) (fun p => by dsimp only; ring)
      (fun p => by dsimp only; ring) (fun p => by simp) (fun p => by simp)
      (fun p => indN (-p.1) (-p.2) * f0 (p.1 + p.2))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [neg_neg]
  have e3 : ∑ p ∈ Fset K, indN p.2 (-p.1) * f0 (p.1 + p.2) = ∑ q ∈ Fset K, indN q.1 q.2 * f0 (-q.2 + q.1) := by
    rw [sum_rot K (fun p => (p.2, -p.1)) (fun q => (-q.2, q.1)) (fun p => by dsimp only; ring)
      (fun p => by dsimp only; ring) (fun p => by simp) (fun p => by simp)
      (fun p => indN p.2 (-p.1) * f0 (p.1 + p.2))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [neg_neg]
  rw [Finset.sum_congr rfl hind, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    e1, e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ q ∈ Fset K, indN q.1 q.2 * f0 (q.1 + q.2) + indN q.1 q.2 * f0 (-q.1 + q.2) +
      indN q.1 q.2 * f0 (-q.1 + -q.2) + indN q.1 q.2 * f0 (-q.2 + q.1) =
      if normdN q.1 q.2 then -4 * ((q.1 : ℤ) : ℂ) else 0 := by
    intro q _
    unfold indN
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      rw [f0_one _ (by omega), f0_three _ (by omega), f0_three _ (by omega), f0_one _ (by omega)]
      push_cast
      ring
    · simp
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.mul_sum]
  have hfil : (Fset K).filter (fun q => normdN q.1 q.2) = Gset K := by
    ext p
    simp only [Finset.mem_filter, mem_Fset, mem_Gset]
    tauto
  rw [hfil]

theorem rot_sum_even (K : ℕ) (hK : K % 2 = 0) :
    ∑ p ∈ Fset K, f0 (p.1 + p.2) = -4 * ∑ p ∈ Gset K, ((p.1 : ℤ) : ℂ) := by
  have hG : ∑ p ∈ Gset K, ((p.1 : ℤ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [mem_Gset] at hp
    obtain ⟨⟨h1, h2, _⟩, h3⟩ := hp
    exfalso
    have := par_sq p.1 p.2
    rw [h3] at this
    omega
  rw [hG, mul_zero]
  refine Finset.sum_involution (fun p _ => (-p.1, -p.2)) (fun p hp => ?_) (fun p hp hne heq => ?_)
    (fun p hp => ?_) (fun p hp => by simp)
  · rw [mem_Fset] at hp
    have hev : (p.1 + p.2) % 2 = 0 := by rw [par_sq, hp]; omega
    show f0 (p.1 + p.2) + f0 (-p.1 + -p.2) = 0
    rw [show -p.1 + -p.2 = -(p.1 + p.2) by ring, f0_neg_even _ hev]
    ring
  · apply hne
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [show p.1 + p.2 = 0 by omega]
    unfold f0
    simp
  · rw [mem_Fset] at hp ⊢
    show (-p.1) ^ 2 + (-p.2) ^ 2 = (K : ℤ)
    linear_combination hp

/-- **GAP B CLOSED**: the lattice fiber identity. -/
theorem lattice_fiber' (K : ℕ) :
    ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) = -4 * hcQ K := by
  rw [fiber_tsum_eq_sum (2 * K) (fun p => (p.2 : ℂ) * (Complex.I * Complex.I ^ p.2)),
    halve_sum K (fun s => (s : ℂ) * (Complex.I * Complex.I ^ s)), hcQ_eq_sum]
  rcases Nat.mod_two_eq_zero_or_one K with h | h
  · exact rot_sum_even K h
  · exact rot_sum_odd K h

theorem famG_even_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m :=
  famG_even_of_parts n hn (fun jk h => gauss_pointwise n hn jk h) lattice_fiber' m hm

/-- **THE FAMILY KERNEL FE v6**: OPEN only at gauss_pointwise (GAP A). -/
theorem fam_kernel_FE_v6 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m) (famG_even_v3 n hn m), famF_closed_clean n hn m]

#print axioms halve_sum
#print axioms rot_sum_odd
#print axioms rot_sum_even
#print axioms lattice_fiber'
#print axioms fam_kernel_FE_v6
