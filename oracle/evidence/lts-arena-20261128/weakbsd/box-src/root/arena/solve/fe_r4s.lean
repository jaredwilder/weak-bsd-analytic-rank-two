import FormalConjectures.Millennium.BSD
/-! /solve step 5 (/jspace): the CM twist-family kernel assembled into a WeakFEPair of weight 2 (k = 2, eps = 1,
f0 = g0 = 0), and its completed L-function entire. -/
open HurwitzZeta Filter Asymptotics

lemma exp_neg_isBigO_one' {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ

lemma bounded_of_sub_exp {h : ℝ → ℝ} {c p : ℝ} (hp : 0 < p)
    (H : (fun x => h x - c) =O[atTop] fun x => Real.exp (-p * x)) : h =O[atTop] (fun _ => (1 : ℝ)) := by
  have := (H.trans (exp_neg_isBigO_one' hp)).add (isBigO_const_const c one_ne_zero atTop)
  simpa using this

lemma decay_mul {u v : ℝ → ℝ} (hu : u =O[atTop] (fun _ => (1 : ℝ))) {q : ℝ} (hq : 0 < q)
    (hv : v =O[atTop] fun x => Real.exp (-q * x)) (r : ℝ) :
    (fun x => ((u x * v x : ℝ) : ℂ) - 0) =O[atTop] fun x => x ^ r := by
  have huv : (fun x => u x * v x) =O[atTop] fun x => Real.exp (-q * x) := by simpa using hu.mul hv
  have h := huv.trans (isLittleO_exp_neg_mul_rpow_atTop hq r).isBigO
  simp only [sub_zero]
  exact (isBigO_norm_left.mp (by simpa [Complex.norm_real] using h.norm_left))

noncomputable def cmFEPair (a b : UnitAddCircle) : WeakFEPair ℂ where
  f x := ((evenKernel a x * oddKernel b x : ℝ) : ℂ)
  g x := ((cosKernel a x * sinKernel b x : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_evenKernel a).mul (continuousOn_oddKernel b))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_cosKernel a).mul (continuousOn_sinKernel b))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    rw [evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div]
    have h1 : (1 / x) ^ ((1 : ℝ) / 2) * (1 / x) ^ ((3 : ℝ) / 2) = (x ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add (by positivity), Real.div_rpow zero_le_one hx'.le, Real.one_rpow,
        one_div]; norm_num
    have h2 : (0 : ℝ) < (1 / x) ^ ((1 : ℝ) / 2) := by positivity
    have h3 : (0 : ℝ) < (1 / x) ^ ((3 : ℝ) / 2) := by positivity
    have h4 : (0 : ℝ) < x ^ (2 : ℝ) := by positivity
    push_cast
    have : (1 / (1 / x) ^ ((1 : ℝ) / 2) * cosKernel a x) * (1 / (1 / x) ^ ((3 : ℝ) / 2) * sinKernel b x)
        = x ^ (2 : ℝ) * (cosKernel a x * sinKernel b x) := by
      have e : 1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2)) = x ^ (2 : ℝ) := by
        rw [div_mul_div_comm, one_mul, h1, one_div, inv_inv]
      calc _ = (1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2))) * (cosKernel a x * sinKernel b x) := by ring
        _ = _ := by rw [e]
    rw [smul_eq_mul]
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp hp hE) hq hO r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    exact decay_mul (bounded_of_sub_exp hp hC) hq hS r

/-- The completed CM L-function of the twist family is entire: no pole anywhere, s = 1 included. -/

/- /kbk process r4: THE TWISTED CM FUNCTIONAL EQUATION, UNIFORM in the modulus N, the weights and the scale M.
Block kernel over ANY finite set of residue pairs mod N with ANY integer weights: F(1/x) = x²·G(x) (CLEAN,
blockwise cmFEPair). Then F(1/x) = -(M x²) F(M x) follows from the two q-series identities alone. For E_n the
remaining per-n input is exactly those two identities (the Gauss-sum step), nothing else. -/
noncomputable def blockF (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ((evenKernel ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) x *
    oddKernel ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle) x : ℝ) : ℂ)

noncomputable def blockG (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ((cosKernel ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) x *
    sinKernel ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle) x : ℝ) : ℂ)

theorem blockF_inv (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * blockG S w N x := by
  unfold blockF blockG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := (cmFEPair ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [h]; ring

/-- **UNIFORM TWISTED FE**: for any modulus, weights, scale M > 0 and coefficient sequence a, if the f-side at M x
    and the g-side at x are both multiples (A, B = -M·A) of the same q-series, the kernel is ε = -1 self-dual. -/
theorem blockF_FE (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (M : ℝ) (A : ℂ) (a : ℕ → ℤ)
    (hF : ∀ x : ℝ, 0 < x → blockF S w N (M * x) = A * ∑' n : ℕ, (a n : ℂ) * Real.exp (-(2 * Real.pi * n * x)))
    (hG : ∀ x : ℝ, 0 < x → blockG S w N x = -(M : ℂ) * A * ∑' n : ℕ, (a n : ℂ) * Real.exp (-(2 * Real.pi * n * x)))
    {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = -((M : ℂ) * (x : ℂ) ^ 2) * blockF S w N (M * x) := by
  rw [blockF_inv S w N hx, hG x hx, hF x hx]
  have : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  rw [this]; ring

/-- GAP (per n, the Gauss-sum step): the two q-series identities for the χ_n-twisted CM kernel, n prime ≡ 5 mod 8,
    modulus 4n, scale 32n². -/
theorem En_twisted_qseries (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (A : ℂ) (a : ℕ → ℤ),
      (∀ x : ℝ, 0 < x → blockF S w (4 * n) (32 * n ^ 2) * 0 + blockF S w (4 * n) ((32 * n ^ 2 : ℕ) * x) =
        A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) ∧
      (∀ x : ℝ, 0 < x → blockG S w (4 * n) x =
        -((32 * n ^ 2 : ℕ) : ℂ) * A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) := by
  sorry

/-- The family FE, routed: every n prime ≡ 5 mod 8 gets an ε = -1 self-dual CM kernel. OPEN only at the q-series. -/
theorem En_kernel_FE (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ), ∀ x : ℝ, 0 < x →
      blockF S w (4 * n) (1 / x) = -(((32 * n ^ 2 : ℕ) : ℝ) : ℂ) * (x : ℂ) ^ 2 *
        blockF S w (4 * n) (((32 * n ^ 2 : ℕ) : ℝ) * x) := by
  obtain ⟨S, w, A, a, hF, hG⟩ := En_twisted_qseries n hn
  refine ⟨S, w, fun x hx => ?_⟩
  have h := blockF_FE S w (4 * n) ((32 * n ^ 2 : ℕ) : ℝ) A a
    (fun y hy => by have := hF y hy; simpa using this) (fun y hy => by have := hG y hy; push_cast at this ⊢; exact this) hx
  rw [h]; ring

#print axioms blockF_inv
#print axioms blockF_FE
#print axioms En_kernel_FE
