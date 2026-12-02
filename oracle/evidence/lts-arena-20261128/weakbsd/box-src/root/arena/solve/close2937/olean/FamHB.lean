import E13Base
/-! /solve step 5 (/jspace): the CM twist-family kernel assembled into a WeakFEPair of weight 2 (k = 2, eps = 1,
f0 = g0 = 0), and its completed L-function entire. -/
open HurwitzZeta Filter Asymptotics

lemma expneg_isBigO_one_fam {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ

lemma bounded_of_sub_exp_fam {h : ℝ → ℝ} {c p : ℝ} (hp : 0 < p)
    (H : (fun x => h x - c) =O[atTop] fun x => Real.exp (-p * x)) : h =O[atTop] (fun _ => (1 : ℝ)) := by
  have := (H.trans (expneg_isBigO_one_fam hp)).add (isBigO_const_const c one_ne_zero atTop)
  simpa using this

lemma decay_mul_fam {u v : ℝ → ℝ} (hu : u =O[atTop] (fun _ => (1 : ℝ))) {q : ℝ} (hq : 0 < q)
    (hv : v =O[atTop] fun x => Real.exp (-q * x)) (r : ℝ) :
    (fun x => ((u x * v x : ℝ) : ℂ) - 0) =O[atTop] fun x => x ^ r := by
  have huv : (fun x => u x * v x) =O[atTop] fun x => Real.exp (-q * x) := by simpa using hu.mul hv
  have h := huv.trans (isLittleO_exp_neg_mul_rpow_atTop hq r).isBigO
  simp only [sub_zero]
  exact (isBigO_norm_left.mp (by simpa [Complex.norm_real] using h.norm_left))

noncomputable def cmFEPair_fam (a b : UnitAddCircle) : WeakFEPair ℂ where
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
    exact decay_mul_fam (bounded_of_sub_exp_fam hp hE) hq hO r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    exact decay_mul_fam (bounded_of_sub_exp_fam hp hC) hq hS r

/-- The completed CM L-function of the twist family is entire: no pole anywhere, s = 1 included. -/

/- /kbk process r4: THE TWISTED CM FUNCTIONAL EQUATION, UNIFORM in the modulus N, the weights and the scale M.
Block kernel over ANY finite set of residue pairs mod N with ANY integer weights: F(1/x) = x²·G(x) (CLEAN,
blockwise cmFEPair_fam). Then F(1/x) = -(M x²) F(M x) follows from the two q-series identities alone. For E_n the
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
  have h := (cmFEPair_fam ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair_fam, one_mul, smul_eq_mul] at h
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

/- /kbk process r5: F-SIDE of En_twisted_qseries, UNIFORM in N: each block evenKernel(p/N)·oddKernel(q/N) at
2N²x is the lattice sum over the residue class, and the weighted block kernel blockF at 2N²x is the
weighted lattice theta. -/
theorem theta_product_hasSum_fam (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-- lattice term of the CM theta at modulus N: X = N·m₂ + q (odd slot), Y = N·m₁ + p (even slot). -/
noncomputable def latTerm (N : ℕ) (p q : ℤ) (x : ℝ) (mn : ℤ × ℤ) : ℝ :=
  ((N * mn.2 + q : ℤ) : ℝ) / N *
    Real.exp (-(2 * Real.pi * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) * x))

/-- One block, ANY modulus N: the lattice expansion at scale 2N²x. -/
theorem blkN_hasSum (N : ℕ) (hN : 0 < N) (p q : ℤ) {x : ℝ} (hx : 0 < x) :
    HasSum (latTerm N p q x)
      (evenKernel (((p : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) *
        oddKernel (((q : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  have h := theta_product_hasSum_fam ((p : ℝ) / N) ((q : ℝ) / N) (t := 2 * N ^ 2 * x) (by positivity)
  refine h.congr_fun ?_
  intro mn
  unfold latTerm
  have e1 : ((mn.2 : ℝ) + (q : ℝ) / N) = ((N * mn.2 + q : ℤ) : ℝ) / N := by
    push_cast; field_simp
  have e2 : ((mn.1 : ℝ) + (p : ℝ) / N) = ((N * mn.1 + p : ℤ) : ℝ) / N := by
    push_cast; field_simp
  rw [e1, e2]
  rw [show Real.exp (-(2 * Real.pi * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) * x)) =
      Real.exp (-Real.pi * (((N * mn.1 + p : ℤ) : ℝ) / N) ^ 2 * (2 * N ^ 2 * x)) *
        Real.exp (-Real.pi * (((N * mn.2 + q : ℤ) : ℝ) / N) ^ 2 * (2 * N ^ 2 * x)) by
    rw [← Real.exp_add]; congr 1; field_simp; ring]
  ring

/-- The whole weighted block kernel, ANY modulus: blockF at 2N²x is the weighted sum of lattice sums. -/
theorem blockF_lattice (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => ∑ i ∈ S, (w i : ℂ) * ((latTerm N i.2 i.1 x mn : ℝ) : ℂ))
      (blockF S w N (2 * N ^ 2 * x)) := by
  unfold blockF
  refine hasSum_sum (fun i _ => ?_)
  have h := (Complex.ofRealCLM.hasSum (blkN_hasSum N hN i.2 i.1 hx)).mul_left (w i : ℂ)
  simpa using h

#print axioms blkN_hasSum
#print axioms blockF_lattice

/- /kbk process r6: THE FAMILY KERNEL, explicit for every n ≡ 5 mod 8. Residues mod N = 4n on the normalized
classes (X odd, Y even, X + Y ≡ 1 mod 4), weight χ_n(X² + Y²) (Jacobi symbol). The ε = -1 self-dual FE is proved
from blockF_FE; OPEN only at the two q-series identities, now stated for THIS explicit kernel. -/
def normdN (X Y : ℤ) : Prop := X % 2 = 1 ∧ Y % 2 = 0 ∧ (X + Y) % 4 = 1
instance (X Y : ℤ) : Decidable (normdN X Y) := by unfold normdN; infer_instance

/-- the explicit family kernel data: residue set and χ_n weights mod 4n. -/
noncomputable def famS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) (4 * n) ×ˢ Finset.Ico (0 : ℤ) (4 * n)).filter (fun i => normdN i.1 i.2)

def famW (n : ℕ) (i : ℤ × ℤ) : ℤ := if normdN i.1 i.2 then jacobiSym (i.1 ^ 2 + i.2 ^ 2) n else 0

/-- GAP Q (per n, explicit): the two q-series identities for famS/famW at modulus 4n, scale M = 2(4n)² = 32n². -/
theorem fam_qseries (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (A : ℂ) (a : ℕ → ℤ),
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
        A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) ∧
      (∀ x : ℝ, 0 < x → blockG (famS n) (famW n) (4 * n) x =
        -((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) := by
  obtain ⟨hp, h8⟩ := hn
  have hN : 0 < 4 * n := by have := hp.pos; omega
  -- F side: the weighted lattice theta (CLEAN, blockF_lattice); collecting X² + Y² = k gives a k.
  have hlat := fun x (hx : (0 : ℝ) < x) => blockF_lattice (famS n) (famW n) (4 * n) hN hx
  sorry

/-- **THE FAMILY SELF-DUAL KERNEL**: every n ≡ 5 mod 8 (prime) has an explicit ε = -1 CM kernel. OPEN at fam_qseries. -/
theorem fam_kernel_FE (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) * x) := by
  obtain ⟨A, a, hF, hG⟩ := fam_qseries n hn
  exact blockF_FE (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2) A a hF hG hx

#print axioms fam_kernel_FE

/- /kbk process r8: G-SIDE lattice expansion, Mathlib's own term shapes (cexp/rexp, explicit casts). -/
open Complex Real in
theorem cos_sin_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun jk : ℤ × ℤ => (cexp (2 * π * I * a * jk.1) * rexp (-π * jk.1 ^ 2 * t)) *
        (-I * jk.2 * cexp (2 * π * I * b * jk.2) * rexp (-π * jk.2 ^ 2 * t)))
      ((cosKernel a t : ℂ) * (sinKernel b t : ℂ)) := by
  have h1 := hasSum_int_cosKernel a ht
  have h2 := hasSum_int_sinKernel b ht
  have s1 : Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ := by
    have e : ∀ n : ℤ, ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ = rexp (-π * n ^ 2 * t) := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show (2 * π * I * a * n : ℂ) = ((2 * π * a * n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [e]
    have := (hasSum_int_evenKernel 0 ht).summable
    simpa using this
  have s2 : Summable fun n : ℤ => ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ := by
    have e : ∀ n : ℤ, ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ =
        |(n : ℝ) * rexp (-π * n ^ 2 * t)| := by
      intro n
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_intCast,
        show (2 * π * I * b * n : ℂ) = ((2 * π * b * n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp_rw [e]
    have := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
    simpa using this
  set f : ℤ → ℂ := fun n => cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t) with hf
  set g : ℤ → ℂ := fun n => -I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t) with hg
  have hs : Summable (fun jk : ℤ × ℤ => f jk.1 * g jk.2) := summable_mul_of_summable_norm (f := f) (g := g) s1 s2
  exact HasSum.mul (f := f) (g := g) h1 h2 hs

#print axioms cos_sin_product_hasSum

/- /kbk process r9: G-SIDE of the family kernel, UNIFORM in N: blockG is the phase-weighted lattice sum
Σ_{(j,k)} Σ_i w_i e^{2πi(j·p_i + k·q_i)/N}·(-I k)·e^{-π(j²+k²)x}, i.e. the finite 2D Fourier transform of the weights. -/
open Complex Real in
theorem blockG_lattice (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun jk : ℤ × ℤ => ∑ i ∈ S, (w i : ℂ) *
        ((cexp (2 * π * I * ((i.2 : ℝ) / N) * jk.1) * rexp (-π * jk.1 ^ 2 * x)) *
          (-I * jk.2 * cexp (2 * π * I * ((i.1 : ℝ) / N) * jk.2) * rexp (-π * jk.2 ^ 2 * x))))
      (blockG S w N x) := by
  unfold blockG
  refine hasSum_sum (fun i _ => ?_)
  have h := (cos_sin_product_hasSum ((i.2 : ℝ) / N) ((i.1 : ℝ) / N) hx).mul_left (w i : ℂ)
  simpa [Complex.ofReal_mul] using h

#print axioms blockG_lattice

/- /kbk process r11: the family FE from the COEFFICIENT-LEVEL dual identity (numerically exact, 0 mismatches for
m ≤ 400 at n = 5, 13: coef_check.py). Real proof: blockF_inv + the two regrouped q-series + cG = -M·cF. -/
theorem fam_FE_of_coeff (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (M : ℝ) (cF cG : ℕ → ℂ)
    (hF : ∀ x : ℝ, 0 < x → blockF S w N (M * x) = ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)))
    (hG : ∀ x : ℝ, 0 < x → blockG S w N x = ∑' m : ℕ, cG m * Real.exp (-(Real.pi * m * x)))
    (hc : ∀ m, cG m = -(M : ℂ) * cF m) {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = -((M : ℂ) * (x : ℂ) ^ 2) * blockF S w N (M * x) := by
  rw [blockF_inv S w N hx, hG x hx, hF x hx]
  simp_rw [hc]
  have h2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  rw [h2]
  have : ∑' m : ℕ, -(M : ℂ) * cF m * Real.exp (-(Real.pi * m * x)) =
      -(M : ℂ) * ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  rw [this]; ring

/-- GAP R (per n): regrouping the CLEAN lattice expansions (blockF_lattice, blockG_lattice) by m = X²+Y² into
    q-series, and the coefficient identity cG(m) = -M·cF(m) for the explicit family kernel. -/
theorem fam_coeff_dual (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ cF cG : ℕ → ℂ,
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) =
        ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x))) ∧
      (∀ x : ℝ, 0 < x → blockG (famS n) (famW n) (4 * n) x = ∑' m : ℕ, cG m * Real.exp (-(Real.pi * m * x))) ∧
      (∀ m, cG m = -((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * cF m) := by
  sorry

/-- **THE FAMILY KERNEL FE**, routed through the coefficient identity. OPEN only at fam_coeff_dual. -/
theorem fam_kernel_FE' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  obtain ⟨cF, cG, hF, hG, hc⟩ := fam_coeff_dual n hn
  exact fam_FE_of_coeff (famS n) (famW n) (4 * n) _ cF cG hF hG hc hx

#print axioms fam_FE_of_coeff
#print axioms fam_kernel_FE'

/- /kbk process r12: PART 1 of fam_coeff_dual, UNIFORM: any HasSum over a lattice of terms c(p)·e^{-π q(p) x}
regroups into the q-series Σ_m (Σ_{q(p)=m} c(p)) e^{-π m x}. Via Mathlib's HasSum.tsum_fiberwise. -/
theorem lattice_regroup {ι : Type*} (c : ι → ℂ) (q : ι → ℕ) {x : ℝ} {a : ℂ}
    (h : HasSum (fun p => c p * Real.exp (-(Real.pi * q p * x))) a) :
    HasSum (fun m : ℕ => (∑' p : q ⁻¹' {m}, c p) * Real.exp (-(Real.pi * m * x))) a := by
  have hf := h.tsum_fiberwise q
  refine hf.congr_fun ?_
  intro m
  rw [← tsum_mul_right]
  congr 1
  funext p
  have hp : q p = m := p.2
  simp only [hp]

/-- consequence in tsum form, as fam_FE_of_coeff consumes it. -/
theorem lattice_regroup_tsum {ι : Type*} (c : ι → ℂ) (q : ι → ℕ) {x : ℝ} {a : ℂ}
    (h : HasSum (fun p => c p * Real.exp (-(Real.pi * q p * x))) a) :
    a = ∑' m : ℕ, (∑' p : q ⁻¹' {m}, c p) * Real.exp (-(Real.pi * m * x)) :=
  (lattice_regroup c q h).tsum_eq.symm

#print axioms lattice_regroup
#print axioms lattice_regroup_tsum

/- /kbk process r13: G side wired, UNIFORM: blockG S w N x = Σ' m, cGof S w N m · e^{-π m x}, with the explicit
coefficient cGof = Σ over j²+k² = m of the phase-weighted (-I k) terms. -/
open Complex Real in
noncomputable def gTerm (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (cexp (2 * π * I * ((i.2 : ℝ) / N) * jk.1) *
    (-I * jk.2 * cexp (2 * π * I * ((i.1 : ℝ) / N) * jk.2)))

def qNorm (jk : ℤ × ℤ) : ℕ := (jk.1 ^ 2 + jk.2 ^ 2).toNat

noncomputable def cGof (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) : ℂ :=
  ∑' p : qNorm ⁻¹' {m}, gTerm S w N p

open Complex Real in
theorem blockG_qseries (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    blockG S w N x = ∑' m : ℕ, cGof S w N m * rexp (-(π * m * x)) := by
  have h := blockG_lattice S w N hx
  have h' : HasSum (fun jk : ℤ × ℤ => gTerm S w N jk * rexp (-(π * qNorm jk * x))) (blockG S w N x) := by
    refine h.congr_fun ?_
    intro jk
    have hq : ((qNorm jk : ℕ) : ℝ) = (jk.1 : ℝ) ^ 2 + (jk.2 : ℝ) ^ 2 := by
      unfold qNorm
      have : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
      rw [show ((jk.1 ^ 2 + jk.2 ^ 2).toNat : ℝ) = ((jk.1 ^ 2 + jk.2 ^ 2 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg this]
      push_cast; ring
    have he : rexp (-(π * (qNorm jk : ℝ) * x)) = rexp (-π * jk.1 ^ 2 * x) * rexp (-π * jk.2 ^ 2 * x) := by
      rw [← Real.exp_add, hq]; congr 1; ring
    unfold gTerm
    rw [he, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  exact lattice_regroup_tsum (gTerm S w N) qNorm h'

#print axioms blockG_qseries

/- /kbk process r13b: F side wired, UNIFORM: blockF S w N (2N²x) = Σ' m, cFof S w N m · e^{-π m x}. -/
def qF (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : ℕ := (2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2)).toNat

noncomputable def fCoef (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : ℂ := ((((N * mn.2 + q : ℤ) : ℝ) / N : ℝ) : ℂ)

theorem blkN_qseries (N : ℕ) (hN : 0 < N) (p q : ℤ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ => (∑' r : qF N p q ⁻¹' {m}, fCoef N p q r) * Real.exp (-(Real.pi * m * x)))
      (((evenKernel (((p : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) *
        oddKernel (((q : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) : ℝ) : ℂ)) := by
  apply lattice_regroup
  have h := Complex.ofRealCLM.hasSum (blkN_hasSum N hN p q hx)
  refine h.congr_fun ?_
  intro mn
  simp only [Complex.ofRealCLM_apply, latTerm, fCoef]
  have hq : ((qF N p q mn : ℕ) : ℝ) = 2 * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) := by
    unfold qF
    have : (0 : ℤ) ≤ 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) := by positivity
    rw [← Int.cast_natCast, Int.toNat_of_nonneg this]
    push_cast; ring
  rw [hq]
  push_cast
  congr 2
  ring

noncomputable def cFof (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ∑' r : qF N i.2 i.1 ⁻¹' {m}, fCoef N i.2 i.1 r

theorem blockF_qseries (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    blockF S w N (2 * N ^ 2 * x) = ∑' m : ℕ, cFof S w N m * Real.exp (-(Real.pi * m * x)) := by
  have hs : HasSum (fun m : ℕ => cFof S w N m * Real.exp (-(Real.pi * m * x))) (blockF S w N (2 * N ^ 2 * x)) := by
    unfold cFof blockF
    simp_rw [Finset.sum_mul]
    refine hasSum_sum (fun i _ => ?_)
    have h := (blkN_qseries N hN i.2 i.1 hx).mul_left (w i : ℂ)
    refine h.congr_fun ?_
    intro m; ring
  exact hs.tsum_eq.symm

#print axioms blockF_qseries

/- /kbk process r14: THE FAMILY KERNEL FE, fully wired: the ONLY input is the finite coefficient identity
cGof(m) = -(2N²)·cFof(m), N = 4n (numerically exact for m ≤ 400 at n = 5, 13: coef_check.py, same conventions:
odd slot X = i.1 paired with k, even slot Y = i.2 paired with j). -/
theorem fam_kernel_FE_of_coeff (n : ℕ) (hn : 0 < n)
    (hcoef : ∀ m : ℕ, cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m)
    {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  have hN : 0 < 4 * n := by omega
  refine fam_FE_of_coeff (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2)
    (cFof (famS n) (famW n) (4 * n)) (cGof (famS n) (famW n) (4 * n)) (fun y hy => ?_)
    (fun y hy => blockG_qseries (famS n) (famW n) (4 * n) hy) hcoef hx
  have h := blockF_qseries (famS n) (famW n) (4 * n) hN hy
  rw [← h]

/-- GAP C (finite, per n): the coefficient identity for the χ_n kernel - the Gauss-sum step. -/
theorem fam_coeff_identity (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m := by
  sorry

/-- **THE FAMILY KERNEL FE** for every prime n ≡ 5 mod 8. OPEN only at the finite identity fam_coeff_identity. -/
theorem fam_kernel_FE_final (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
  fam_kernel_FE_of_coeff n hn.1.pos (fam_coeff_identity n hn) hx

#print axioms fam_kernel_FE_of_coeff
#print axioms fam_kernel_FE_final

/- /kbk process r16: fam_coeff_identity SPLIT into two one-sided closed forms against 32a's Hecke coefficient
hc(k) = Σ_{normalized X²+Y²=k} X (both numerically exact, k ≤ 150, n = 5, 13: hecke_check.py):
  F: cFof(2k) = χ_n(k)·hc(k)/N,   G: cGof(2k) = -2N·χ_n(k)·hc(k),   both 0 at odd m.
Then cGof = -(2N²)·cFof is ALGEBRA (proved here). -/
noncomputable def hcQ (k : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k}, ((p.1.1 : ℤ) : ℂ)

noncomputable def famH (n : ℕ) (m : ℕ) : ℂ :=
  if m % 2 = 0 then (jacobiSym ((m / 2 : ℕ) : ℤ) n : ℂ) * hcQ (m / 2) / ((4 * n : ℕ) : ℂ) else 0

/-- GAP F (closed form, F side): a regrouping of the definitions (χ_n depends only on X²+Y²). -/
theorem famF_closed (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  sorry

/-- GAP G (closed form, G side): the Gauss-sum evaluation. -/
theorem famG_closed (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  sorry

/-- fam_coeff_identity from the two closed forms (real proof). -/
theorem fam_coeff_identity_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m := by
  rw [famG_closed n hn m, famF_closed n hn m]

/-- **THE FAMILY KERNEL FE**, now OPEN only at the two closed forms famF_closed / famG_closed. -/
theorem fam_kernel_FE_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
  fam_kernel_FE_of_coeff n hn.1.pos (fam_coeff_identity_split n hn) hx

#print axioms fam_coeff_identity_split
#print axioms fam_kernel_FE_split

/- /kbk process r17: famF_closed at ODD m, proved: every F-side exponent qF = 2(X²+Y²) is even, so the odd-m
fibers are empty and cFof m = 0 = famH n m. Plus the both-sides-vanish half of famG at odd m reduced to fibers. -/
theorem qF_even (N : ℕ) (p q : ℤ) (mn : ℤ × ℤ) : qF N p q mn % 2 = 0 := by
  unfold qF
  have h0 : (0 : ℤ) ≤ 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) := by positivity
  have h : ((2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2)).toNat : ℤ) = 2 * ((N * mn.2 + q) ^ 2 + (N * mn.1 + p) ^ 2) :=
    Int.toNat_of_nonneg h0
  omega

theorem cFof_odd (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) (hm : m % 2 = 1) :
    cFof S w N m = 0 := by
  unfold cFof
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hE : IsEmpty (qF N i.2 i.1 ⁻¹' {m}) := by
    refine ⟨fun r => ?_⟩
    have h1 : qF N i.2 i.1 r.1 = m := r.2
    have h2 := qF_even N i.2 i.1 r.1
    omega
  rw [tsum_empty, mul_zero]

theorem famF_closed_odd (n : ℕ) (m : ℕ) (hm : m % 2 = 1) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_odd _ _ _ m hm]
  unfold famH
  rw [if_neg (by omega)]

#print axioms famF_closed_odd

/- /kbk process r18: famF_closed (even m), WEIGHT HALF: a normalized lattice point's residue pair mod 4n is
normalized, and its weight is the Jacobi symbol of the point's OWN norm: famW n (X mod 4n, Y mod 4n) = (X²+Y² / n). -/
theorem normdN_mod (n : ℕ) (hn : 0 < n) (X Y : ℤ) (h : normdN X Y) :
    normdN (X % (4 * n : ℕ)) (Y % (4 * n : ℕ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd : ((4 : ℤ)) ∣ ((4 * n : ℕ) : ℤ) := ⟨n, by push_cast; ring⟩
  have e2 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 2 = Z % 2 := fun Z =>
    Int.emod_emod_of_dvd Z (dvd_trans ⟨2, by norm_num⟩ hd)
  have e4 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 4 = Z % 4 := fun Z => Int.emod_emod_of_dvd Z hd
  refine ⟨by rw [e2]; exact h1, by rw [e2]; exact h2, ?_⟩
  rw [Int.add_emod, e4, e4, ← Int.add_emod]; exact h3

theorem famW_residue (n : ℕ) (hn : 0 < n) (X Y : ℤ) (h : normdN X Y) :
    famW n (X % (4 * n : ℕ), Y % (4 * n : ℕ)) = jacobiSym (X ^ 2 + Y ^ 2) n := by
  unfold famW
  rw [if_pos (normdN_mod n hn X Y h)]
  have hd : ((n : ℕ) : ℤ) ∣ ((4 * n : ℕ) : ℤ) := ⟨4, by push_cast; ring⟩
  rw [jacobiSym.mod_left, jacobiSym.mod_left (X ^ 2 + Y ^ 2)]
  congr 1
  have eX : X % ((4 * n : ℕ) : ℤ) % (n : ℤ) = X % n := Int.emod_emod_of_dvd X hd
  have eY : Y % ((4 * n : ℕ) : ℤ) % (n : ℤ) = Y % n := Int.emod_emod_of_dvd Y hd
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, eX, Int.mul_emod (Y % _), eY, ← Int.mul_emod,
    ← Int.mul_emod]
  rw [pow_two X, pow_two Y, Int.add_emod (X * X)]

#print axioms famW_residue

/- /kbk process r19: famF_closed (even m), REINDEX HALF: block lattice points ↔ global normalized points.
blockPt i r = (N r.2 + i.1, N r.1 + i.2) and its inverse from a point's residues and quotients. -/
def blockPt (N : ℕ) (i : ℤ × ℤ) (r : ℤ × ℤ) : ℤ × ℤ := (N * r.2 + i.1, N * r.1 + i.2)

def blockOf (N : ℕ) (p : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((p.1 % (N : ℤ), p.2 % (N : ℤ)), (p.2 / (N : ℤ), p.1 / (N : ℤ)))

/-- every point is recovered from its block and block coordinates. -/
theorem blockPt_blockOf (N : ℕ) (p : ℤ × ℤ) : blockPt N (blockOf N p).1 (blockOf N p).2 = p := by
  unfold blockPt blockOf
  ext
  · show (N : ℤ) * (p.1 / N) + p.1 % N = p.1
    first | exact Int.mul_ediv_add_emod p.1 (N : ℤ) | (have := Int.emod_add_mul_ediv p.1 (N : ℤ); linarith)
  · show (N : ℤ) * (p.2 / N) + p.2 % N = p.2
    first | exact Int.mul_ediv_add_emod p.2 (N : ℤ) | (have := Int.emod_add_mul_ediv p.2 (N : ℤ); linarith)

/-- block coordinates are recovered from the point, for residues in range (block injectivity). -/
theorem blockOf_blockPt (N : ℕ) (hN : 0 < N) (i r : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N) :
    blockOf N (blockPt N i r) = (i, r) := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  unfold blockOf blockPt
  have a1 : ((N : ℤ) * r.2 + i.1) % N = i.1 := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h1.1 h1.2
  have a2 : ((N : ℤ) * r.1 + i.2) % N = i.2 := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h2.1 h2.2
  have b1 : ((N : ℤ) * r.2 + i.1) / N = r.2 := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt h1.1 h1.2, zero_add]
  have b2 : ((N : ℤ) * r.1 + i.2) / N = r.1 := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt h2.1 h2.2, zero_add]
  simp [a1, a2, b1, b2]

/-- a block lattice point's F-exponent is twice its norm, and its coefficient is X/N. -/
theorem qF_blockPt (N : ℕ) (i r : ℤ × ℤ) :
    ((qF N i.2 i.1 r : ℕ) : ℤ) = 2 * ((blockPt N i r).1 ^ 2 + (blockPt N i r).2 ^ 2) := by
  unfold qF blockPt
  have h0 : (0 : ℤ) ≤ 2 * ((N * r.2 + i.1) ^ 2 + (N * r.1 + i.2) ^ 2) := by positivity
  rw [Int.toNat_of_nonneg h0]

#print axioms blockPt_blockOf
#print axioms blockOf_blockPt
#print axioms qF_blockPt

/- /kbk process r20: famF_closed ASSEMBLY, PER-BLOCK STEP: one block's fiber tsum equals the tsum over the actual
lattice points in residue class i with 2(X²+Y²) = m, of X/N. Equiv built from blockPt/blockOf (CLEAN r19). -/
def blockFiber (N : ℕ) (i : ℤ × ℤ) (m : ℕ) : Type :=
  {p : ℤ × ℤ // p.1 % (N : ℤ) = i.1 ∧ p.2 % (N : ℤ) = i.2 ∧ 2 * (p.1 ^ 2 + p.2 ^ 2) = (m : ℤ)}

noncomputable def blockEquiv (N : ℕ) (hN : 0 < N) (i : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N)
    (m : ℕ) : (qF N i.2 i.1 ⁻¹' {m}) ≃ blockFiber N i m where
  toFun r := ⟨blockPt N i r.1, by
    have hb := blockOf_blockPt N hN i r.1 h1 h2
    have hr : qF N i.2 i.1 r.1 = m := r.2
    have hq := qF_blockPt N i r.1
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun z => z.1.1) hb; simpa [blockOf] using this
    · have := congrArg (fun z => z.1.2) hb; simpa [blockOf] using this
    · rw [← hq, hr]⟩
  invFun p := ⟨(blockOf N p.1).2, by
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    show qF N i.2 i.1 (blockOf N p.1).2 = m
    have hq := qF_blockPt N i (blockOf N p.1).2
    have hpt : blockPt N i (blockOf N p.1).2 = p.1 := by
      have := blockPt_blockOf N p.1
      have hi : (blockOf N p.1).1 = i := by
        unfold blockOf; ext <;> simp [hp1, hp2]
      rw [hi] at this; exact this
    rw [hpt] at hq
    have : ((qF N i.2 i.1 (blockOf N p.1).2 : ℕ) : ℤ) = (m : ℤ) := by rw [hq, hp3]
    exact_mod_cast this⟩
  left_inv r := by
    apply Subtype.ext
    have hb := blockOf_blockPt N hN i r.1 h1 h2
    simp only
    rw [hb]
  right_inv p := by
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    apply Subtype.ext
    simp only
    have := blockPt_blockOf N p.1
    have hi : (blockOf N p.1).1 = i := by
      unfold blockOf; ext <;> simp [hp1, hp2]
    rw [hi] at this; exact this

/-- one block's fiber sum, as a sum over actual lattice points. -/
theorem block_fiber_tsum (N : ℕ) (hN : 0 < N) (i : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N)
    (m : ℕ) :
    ∑' r : qF N i.2 i.1 ⁻¹' {m}, fCoef N i.2 i.1 r = ∑' p : blockFiber N i m, ((((p.1.1 : ℤ) : ℝ) / N : ℝ) : ℂ) := by
  rw [← (blockEquiv N hN i h1 h2 m).tsum_eq]
  rfl

#print axioms block_fiber_tsum

/- /solve#3 step 9: famF_closed ASSEMBLY. Real proof: every block of famS has residues in [0, 4n), so each fiber
tsum becomes a sum over actual lattice points (block_fiber_tsum), and each nonempty block carries weight
χ_n(m/2) (famW_residue). OPEN only at the disjoint-union step (blocks → global normalized fiber). -/
theorem famS_range (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) :
    (0 ≤ i.1 ∧ i.1 < ((4 * n : ℕ) : ℤ)) ∧ (0 ≤ i.2 ∧ i.2 < ((4 * n : ℕ) : ℤ)) := by
  unfold famS at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hi
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, _⟩ := hi
  refine ⟨⟨a, by exact_mod_cast b⟩, ⟨c, by exact_mod_cast d⟩⟩

theorem cFof_blocks (n : ℕ) (hn : 0 < n) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m =
      ∑ i ∈ famS n, (famW n i : ℂ) * ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  unfold cFof
  refine Finset.sum_congr rfl (fun i hi => ?_)
  obtain ⟨h1, h2⟩ := famS_range n i hi
  rw [block_fiber_tsum (4 * n) (by omega) i h1 h2 m]

/-- a point of a block's fiber pins the block's weight to χ_n of the point's norm. -/
theorem famW_of_fiber (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ)
    (p : blockFiber (4 * n) i m) (hpn : normdN p.1.1 p.1.2) :
    famW n i = jacobiSym (p.1.1 ^ 2 + p.1.2 ^ 2) n := by
  obtain ⟨hp1, hp2, _⟩ := p.2
  have := famW_residue n hn p.1.1 p.1.2 hpn
  rw [hp1, hp2] at this
  simpa using this

/-- GAP (disjoint union): the blocks' fibers, weighted, assemble into famH n m. -/
theorem famF_closed_even (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_blocks n hn.1.pos m]
  sorry

/-- **famF_closed**, all m: odd CLEAN (famF_closed_odd), even routed through cFof_blocks. -/
theorem famF_closed' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact famF_closed_even n hn m h
  · exact famF_closed_odd n m h

#print axioms cFof_blocks
#print axioms famW_of_fiber
#print axioms famF_closed'

/- /solve#3 step 10: famF_closed_even, WEIGHT FACTORING proved: every block weight times its fiber sum equals
χ_n(m/2) times the fiber sum (empty fiber: both 0; nonempty: the point pins the weight). OPEN only at the merge
Σ_i (fiber sum of block i) = hcQ(m/2)/N. -/
theorem normdN_of_residue (n : ℕ) (X Y : ℤ) (i : ℤ × ℤ) (hi : normdN i.1 i.2)
    (h1 : X % ((4 * n : ℕ) : ℤ) = i.1) (h2 : Y % ((4 * n : ℕ) : ℤ) = i.2) : normdN X Y := by
  obtain ⟨a, b, c⟩ := hi
  have hd : ((4 : ℤ)) ∣ ((4 * n : ℕ) : ℤ) := ⟨n, by push_cast; ring⟩
  have e2 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 2 = Z % 2 := fun Z =>
    Int.emod_emod_of_dvd Z (dvd_trans ⟨2, by norm_num⟩ hd)
  have e4 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 4 = Z % 4 := fun Z => Int.emod_emod_of_dvd Z hd
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2 X, h1]; exact a
  · rw [← e2 Y, h2]; exact b
  · rw [Int.add_emod, ← e4 X, ← e4 Y, h1, h2, ← Int.add_emod]; exact c

theorem weight_factor (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ) (hm : m % 2 = 0) :
    (famW n i : ℂ) * ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) =
      (jacobiSym ((m / 2 : ℕ) : ℤ) n : ℂ) *
        ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  by_cases hE : IsEmpty (blockFiber (4 * n) i m)
  · rw [tsum_empty, mul_zero, mul_zero]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨p⟩ := hE
    have hin : normdN i.1 i.2 := by
      unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
    obtain ⟨hp1, hp2, hp3⟩ := p.2
    have hpn := normdN_of_residue n p.1.1 p.1.2 i hin hp1 hp2
    have hw := famW_of_fiber n hn i hi m p hpn
    have hk : p.1.1 ^ 2 + p.1.2 ^ 2 = ((m / 2 : ℕ) : ℤ) := by
      have : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by push_cast; omega
      omega
    rw [hw, hk]

/-- famF_closed_even, weights factored: OPEN only at the fiber merge. -/
theorem famF_closed_even' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rw [cFof_blocks n hn.1.pos m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn.1.pos i hi m hm), ← Finset.mul_sum]
  unfold famH
  rw [if_pos hm]
  -- MERGE GAP: Σ_{i∈famS} Σ'_{blockFiber i} X/N = hcQ(m/2)/N (disjoint union of residue classes = normalized fiber)
  sorry

#print axioms weight_factor
#print axioms famF_closed_even'

/- /solve#3 step 11: the MERGE wall's finiteness spine: every norm fiber {X²+Y² = k} is finite (inside the box
[-k,k]²), so every fiber tsum in famF_closed_even' / hcQ is a finite sum (summability free). -/
theorem norm_fiber_finite (k : ℕ) : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)}.Finite := by
  refine (Set.finite_Icc ((-(k : ℤ)), (-(k : ℤ))) ((k : ℤ), (k : ℤ))).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  have h1 : p.1 ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg p.1]
  have a1 : |p.1| ≤ (k : ℤ) := by nlinarith [sq_abs p.1, abs_nonneg p.1, Int.le_self_sq |p.1|]
  have a2 : |p.2| ≤ (k : ℤ) := by nlinarith [sq_abs p.2, abs_nonneg p.2, Int.le_self_sq |p.2|]
  rw [abs_le] at a1 a2
  exact ⟨⟨a1.1, a2.1⟩, ⟨a1.2, a2.2⟩⟩

/-- hcQ's index type is finite: the normalized fiber sits inside the norm fiber. -/
theorem hcQ_fiber_finite (k : ℕ) : Finite {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} := by
  have hf := (norm_fiber_finite k).subset (show {p : ℤ × ℤ | normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} ⊆
    {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)} from fun p hp => hp.2)
  exact hf.to_subtype

/-- every block fiber is finite too (2·norm = m). -/
theorem blockFiber_finite (N : ℕ) (i : ℤ × ℤ) (m : ℕ) : Finite (blockFiber N i m) := by
  have hf := (norm_fiber_finite (m / 2)).subset (show {p : ℤ × ℤ | p.1 % (N : ℤ) = i.1 ∧ p.2 % (N : ℤ) = i.2 ∧
      2 * (p.1 ^ 2 + p.2 ^ 2) = (m : ℤ)} ⊆ {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = ((m / 2 : ℕ) : ℤ)} from by
    intro p hp
    obtain ⟨_, _, h3⟩ := hp
    show p.1 ^ 2 + p.2 ^ 2 = ((m / 2 : ℕ) : ℤ)
    omega)
  exact hf.to_subtype

#print axioms norm_fiber_finite
#print axioms hcQ_fiber_finite
#print axioms blockFiber_finite

/- /solve#3 step 13 kbk r1: the fiber merge, finite form. Gset k = normalized lattice points of norm k as a Finset
(inside the box [-k,k]²); hcQ k = Σ_{p ∈ Gset k} X. -/
def Gset (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter (fun p => normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k)

theorem mem_Gset (k : ℕ) (p : ℤ × ℤ) : p ∈ Gset k ↔ normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k := by
  unfold Gset
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hp := h.2
    have a1 : |p.1| ≤ (k : ℤ) := by nlinarith [sq_abs p.1, abs_nonneg p.1, Int.le_self_sq |p.1|, sq_nonneg p.2]
    have a2 : |p.2| ≤ (k : ℤ) := by nlinarith [sq_abs p.2, abs_nonneg p.2, Int.le_self_sq |p.2|, sq_nonneg p.1]
    rw [abs_le] at a1 a2
    exact ⟨⟨a1.1, a1.2⟩, ⟨a2.1, a2.2⟩⟩

theorem hcQ_eq_sum (k : ℕ) : hcQ k = ∑ p ∈ Gset k, ((p.1 : ℤ) : ℂ) := by
  unfold hcQ
  let e : {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} ≃ (Gset k : Set (ℤ × ℤ)) :=
    Equiv.subtypeEquivRight (fun p => by rw [Finset.mem_coe, mem_Gset])
  rw [← e.symm.tsum_eq]
  exact Finset.tsum_subtype (Gset k) (fun p => ((p.1 : ℤ) : ℂ))

#print axioms hcQ_eq_sum

/- /solve#3 step 13 kbk r1: block fibers in finite form, the residue partition, and famF_closed_even CLOSED. -/
theorem block_tsum_eq_sum (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (m : ℕ) (hm : m % 2 = 0) :
    ∑' p : blockFiber (4 * n) i m, ((((p.1.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) =
      ∑ p ∈ (Gset (m / 2)).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2),
        ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ) := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  let S := (Gset (m / 2)).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2)
  let e : blockFiber (4 * n) i m ≃ (S : Set (ℤ × ℤ)) := Equiv.subtypeEquivRight (fun p => by
    rw [Finset.mem_coe, Finset.mem_filter, mem_Gset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨normdN_of_residue n p.1 p.2 i hin h1 h2, by omega⟩, h1, h2⟩
    · rintro ⟨⟨_, h3⟩, h1, h2⟩
      exact ⟨h1, h2, by omega⟩)
  rw [← e.symm.tsum_eq]
  exact Finset.tsum_subtype S (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))

/-- the residue classes mod 4n partition the normalized fiber. -/
theorem residue_partition (n : ℕ) (hn : 0 < n) (k : ℕ) (f : ℤ × ℤ → ℂ) :
    ∑ i ∈ famS n, ∑ p ∈ (Gset k).filter (fun p => p.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ p.2 % ((4 * n : ℕ) : ℤ) = i.2), f p =
      ∑ p ∈ Gset k, f p := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Gset k) (t := famS n)
    (g := fun p : ℤ × ℤ => (p.1 % ((4 * n : ℕ) : ℤ), p.2 % ((4 * n : ℕ) : ℤ))) (f := f) (fun p hp => by
      rw [mem_Gset] at hp
      unfold famS
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      have hN : (0 : ℤ) < ((4 * n : ℕ) : ℤ) := by exact_mod_cast (show 0 < 4 * n by omega)
      exact ⟨⟨⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩,
        ⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩⟩,
        normdN_mod n hn p.1 p.2 hp.1⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext p; simp only [Finset.mem_filter, Prod.ext_iff]

/-- **famF_closed_even, CLOSED.** -/
theorem famF_closed_even_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  have hn0 := hn.1.pos
  rw [cFof_blocks n hn0 m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn0 i hi m hm), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => block_tsum_eq_sum n hn0 i hi m hm)]
  rw [residue_partition n hn0 (m / 2) (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))]
  unfold famH
  rw [if_pos hm, hcQ_eq_sum, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  push_cast; ring

theorem famF_closed_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact famF_closed_even_clean n hn m h
  · exact famF_closed_odd n m h

#print axioms famF_closed_clean

/- /solve#3 step 13: the family kernel FE, routed through the CLEAN famF_closed_clean; OPEN only at the G-side
Gauss sum, split by parity of m: odd m (cancellation of j²+k² odd fibers) and even m = 2k (Gauss sum of χ_n). -/
theorem famG_closed_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ)
    (hodd : m % 2 = 1 → cGof (famS n) (famW n) (4 * n) m = 0)
    (heven : m % 2 = 0 → cGof (famS n) (famW n) (4 * n) m =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact heven h
  · rw [hodd h]; unfold famH; rw [if_neg (by omega)]; ring

/-- GAP G-odd: odd-norm fibers cancel. -/
theorem famG_odd (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  sorry

/-- GAP G-even: the Gauss-sum evaluation at m = 2k. -/
theorem famG_even (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  sorry

/-- **THE FAMILY KERNEL FE** (every prime n ≡ 5 mod 8): F side CLEAN; OPEN only at famG_odd / famG_even. -/
theorem fam_kernel_FE_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd n hn m) (famG_even n hn m), famF_closed_clean n hn m]

#print axioms famG_closed_split
#print axioms fam_kernel_FE_v3

/- /solve#3 step 13: THE FROZEN TARGET at the analytic seam: weak BSD for the congruent curve y² = x³ - n²x,
n prime ≡ 5 mod 8, rank 1, from the family kernel FE (F side CLEAN, G side = famG_odd/famG_even) + the Mellin
match of the kernel to the curve's L-series + a nonzero log-moment. -/
theorem En_weakBSD_from_kernel (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W : WeierstrassCurve ℚ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  -- the ε = -1 self-dual kernel FE for this n (OPEN only at famG_odd / famG_even)
  have hFE : ∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) :=
    fun x hx => fam_kernel_FE_v3 n hn hx
  -- GAP: Mellin(blockF)·G = W.LSeries (q-series coefficients = W.LFunction via famF_closed_clean + coefficient
  -- match), the log-moment certificate, then weakBSD_of_order_one.
  sorry

#print axioms En_weakBSD_from_kernel

/- /solve#3 step 14: famG_odd re-aimed - it is POINTWISE: at every lattice point with j²+k² odd, gTerm = 0
(the (2n,2n) residue shift fixes the weights and flips the phase by e^{πi(j+k)} = -1). Numerically 480/480 at
n = 5, 13 (godd_check.py). Real proof: pointwise vanishing ⇒ cGof(odd m) = 0. -/
theorem cGof_zero_of_pointwise (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ)
    (h : ∀ jk : ℤ × ℤ, qNorm jk = m → gTerm S w N jk = 0) : cGof S w N m = 0 := by
  unfold cGof
  have : ∀ p : qNorm ⁻¹' {m}, gTerm S w N p = 0 := fun p => h p.1 p.2
  simp_rw [this, tsum_zero]

/-- GAP (finite, symmetry): gTerm vanishes at odd-norm lattice points for the χ_n kernel. -/
theorem gTerm_odd_zero (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  sorry

theorem famG_odd' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => gTerm_odd_zero n hn jk ?_)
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

#print axioms cGof_zero_of_pointwise
#print axioms famG_odd'

/- /solve#3 step 14: gphase_shift PROVED (the (2n,2n) shift multiplies the phase by (-1)^j (-1)^k = -1),
so gTerm vanishes at every odd-norm lattice point, famG_odd is CLEAN, and the family kernel FE is OPEN only at
famG_even (the Gauss-sum closed form). -/
def shiftN (n : ℕ) (i : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1 + 2 * n) % ((4 * n : ℕ) : ℤ), (i.2 + 2 * n) % ((4 * n : ℕ) : ℤ))

theorem famS_range' (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) :
    i.1 % ((4 * n : ℕ) : ℤ) = i.1 ∧ i.2 % ((4 * n : ℕ) : ℤ) = i.2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := famS_range n i hi
  exact ⟨Int.emod_eq_of_lt a b, Int.emod_eq_of_lt c d⟩

theorem normdN_shift (n : ℕ) (X Y : ℤ) (h : normdN X Y) : normdN (X + 2 * n) (Y + 2 * n) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨by omega, by omega, by omega⟩

theorem shiftN_mem (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n i ∈ famS n := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  unfold famS shiftN
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  have hN : (0 : ℤ) < ((4 * n : ℕ) : ℤ) := by exact_mod_cast (show 0 < 4 * n by omega)
  exact ⟨⟨⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩,
    ⟨Int.emod_nonneg _ hN.ne', by exact_mod_cast Int.emod_lt_of_pos _ hN⟩⟩,
    normdN_mod n hn _ _ (normdN_shift n i.1 i.2 hin)⟩

theorem shiftN_invol (n : ℕ) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n (shiftN n i) = i := by
  obtain ⟨h1, h2⟩ := famS_range' n i hi
  unfold shiftN
  ext
  · show ((i.1 + 2 * n) % ((4 * n : ℕ) : ℤ) + 2 * n) % ((4 * n : ℕ) : ℤ) = i.1
    rw [Int.emod_add_emod, show i.1 + 2 * (n : ℤ) + 2 * n = i.1 + ((4 * n : ℕ) : ℤ) * 1 by push_cast; ring,
      Int.add_mul_emod_self_left, h1]
  · show ((i.2 + 2 * n) % ((4 * n : ℕ) : ℤ) + 2 * n) % ((4 * n : ℕ) : ℤ) = i.2
    rw [Int.emod_add_emod, show i.2 + 2 * (n : ℤ) + 2 * n = i.2 + ((4 * n : ℕ) : ℤ) * 1 by push_cast; ring,
      Int.add_mul_emod_self_left, h2]

theorem shiftN_ne (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : shiftN n i ≠ i := by
  obtain ⟨h1, _⟩ := famS_range' n i hi
  obtain ⟨⟨a, b⟩, _⟩ := famS_range n i hi
  intro h
  have h' := congrArg Prod.fst h
  simp only [shiftN] at h'
  have hN : ((4 * n : ℕ) : ℤ) = 4 * n := by push_cast; ring
  rw [hN] at h' b
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rcases lt_or_ge (i.1 + 2 * n) (4 * n) with hl | hl
  · rw [Int.emod_eq_of_lt (by omega) hl] at h'; omega
  · have e : i.1 + 2 * (n : ℤ) = (i.1 + 2 * n - 4 * n) + 4 * n * 1 := by ring
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega

theorem famW_shift (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) : famW n (shiftN n i) = famW n i := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  obtain ⟨h1, h2⟩ := famS_range' n i hi
  have hA := famW_residue n hn (i.1 + 2 * n) (i.2 + 2 * n) (normdN_shift n i.1 i.2 hin)
  have hB := famW_residue n hn i.1 i.2 hin
  rw [h1, h2] at hB
  unfold shiftN
  rw [hA, hB, jacobiSym.mod_left, jacobiSym.mod_left (i.1 ^ 2 + i.2 ^ 2)]
  congr 1
  have : (i.1 + 2 * n) ^ 2 + (i.2 + 2 * n) ^ 2 = (i.1 ^ 2 + i.2 ^ 2) + (n : ℤ) * (4 * i.1 + 4 * i.2 + 8 * n) := by ring
  rw [this, Int.add_mul_emod_self_left]

/-- The half-period phase law: shifting a residue by 2n mod 4n multiplies e^{2πi a j/4n} by (-1)^j. -/
theorem phase_half_fam (n : ℕ) (hn : 0 < n) (a j : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((((a + 2 * n) % ((4 * n : ℕ) : ℤ) : ℤ) : ℝ) / (4 * n : ℕ)) * j) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j) * (-1 : ℂ) ^ j := by
  rw [Int.emod_def]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j) * (-1 : ℂ) ^ j =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (4 * n : ℕ)) * j + (j : ℂ) * (Real.pi * Complex.I) +
        ((-(((a + 2 * n) / ((4 * n : ℕ) : ℤ)) * j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]]
  congr 1
  push_cast
  field_simp
  ring

/-- PROVED (was the GAP): the shift flips each block's phase term when j + k is odd. -/
theorem gphase_shift (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) (hi : i ∈ famS n) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    (Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * (((shiftN n i).1 : ℝ) / (4 * n : ℕ)) * jk.2))) =
    -(Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2))) := by
  rw [show (shiftN n i).2 = (i.2 + 2 * n) % ((4 * n : ℕ) : ℤ) from rfl,
    show (shiftN n i).1 = (i.1 + 2 * n) % ((4 * n : ℕ) : ℤ) from rfl,
    phase_half_fam n hn i.2 jk.1, phase_half_fam n hn i.1 jk.2]
  have hodd' : Odd (jk.1 + jk.2) := Int.odd_iff.mpr hodd
  have hpm : (-1 : ℂ) ^ jk.1 * (-1 : ℂ) ^ jk.2 = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hodd'.neg_one_zpow]
  linear_combination (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
      (-Complex.I * jk.2 * Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2))) * hpm

/-- gTerm vanishes at every odd-norm lattice point (shift involution). -/
theorem gTerm_odd_zero' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  have hn0 := hn.1.pos
  unfold gTerm
  refine Finset.sum_involution (fun i _ => shiftN n i) (fun i hi => ?_) (fun i hi _ => shiftN_ne n hn0 i hi)
    (fun i hi => shiftN_mem n hn0 i hi) (fun i hi => shiftN_invol n i hi)
  rw [famW_shift n hn0 i hi, gphase_shift n hn0 i hi jk hodd]
  ring

/-- **famG_odd, CLEAN route**: odd-m G coefficients vanish. -/
theorem famG_odd_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => gTerm_odd_zero' n hn jk ?_)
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
theorem fam_kernel_FE_v4 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m) (famG_even n hn m), famF_closed_clean n hn m]

#print axioms phase_half_fam
#print axioms gphase_shift
#print axioms famG_odd_clean
#print axioms fam_kernel_FE_v4

/- /solve#3 step 14: famG_even reduced by a REAL proof to two exact statements, both verified numerically
(geven_split_check.py: A 313/313 lattice points at n = 5, 13, 29; B 200/200 K):
 (A) gauss_pointwise: j+k even => Σ_i χ_n(X²+Y²) e((Yj+Xk)/4n) = -2n·χ_n((j²+k²)/2)·i^k  (CRT: Z/4 × Z/n,
     the Z/n factor is quad_twisted_sum, CLEAN in the peer's e13close.lean)
 (B) lattice_fiber: Σ_{j²+k²=2K} k·i^(k+1) = -4·hcQ(K)  (the (j,k) ↦ ((j+k)/2,(k-j)/2) Gaussian halving) -/
open Complex in
noncomputable def gaussT (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (cexp (2 * Real.pi * I * ((i.2 : ℝ) / N) * jk.1) * cexp (2 * Real.pi * I * ((i.1 : ℝ) / N) * jk.2))

theorem gTerm_eq_gaussT (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) :
    gTerm S w N jk = -Complex.I * jk.2 * gaussT S w N jk := by
  unfold gTerm gaussT
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem even_of_norm_even (j k : ℤ) (K : ℕ) (h : j ^ 2 + k ^ 2 = 2 * (K : ℤ)) : (j + k) % 2 = 0 := by
  have e : (j + k) % 2 = (j ^ 2 + k ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (j ^ 2), pow_two, pow_two, Int.mul_emod j, Int.mul_emod k]
    rcases Int.emod_two_eq_zero_or_one j with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one k with h2 | h2 <;>
      simp [h1, h2]
  rw [e, h]; omega

/-- **famG_even from (A) + (B)** - a real proof: pointwise Gauss sum, factor the constant out of the fiber
tsum, the lattice identity, and the arithmetic -2(4n)²·χ(K)hcQ(K)/(4n) = -8n·χ(K)hcQ(K). -/
theorem famG_even_of_parts (n : ℕ) (hn : n.Prime ∧ n % 8 = 5)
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
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.1.ne_zero
  push_cast
  field_simp

/-- GAP A (Gauss sum, CRT Z/4 × Z/n; Z/n factor = quad_twisted_sum). -/
theorem gauss_pointwise (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  sorry

/-- GAP B (lattice, Gaussian halving (j,k) ↦ ((j+k)/2, (k-j)/2)). -/
theorem lattice_fiber (K : ℕ) :
    ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) = -4 * hcQ K := by
  sorry

theorem famG_even_v2 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m :=
  famG_even_of_parts n hn (fun jk h => gauss_pointwise n hn jk h) lattice_fiber m hm

/-- **THE FAMILY KERNEL FE v5**: F CLEAN, G-odd CLEAN, G-even = famG_even_of_parts (CLEAN) at GAP A + GAP B. -/
theorem fam_kernel_FE_v5 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m) (famG_even_v2 n hn m), famF_closed_clean n hn m]

#print axioms gTerm_eq_gaussT
#print axioms famG_even_of_parts
#print axioms fam_kernel_FE_v5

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

open ZMod

/-- THE SYMBOLIC DUAL CHARACTER SUM, any odd prime p and any additive character ψ of ZMod p: for the quadratic
    character χ, Σ_a χ(a)·ψ(a·b) = χ(b)·g(χ,ψ) for EVERY b (including b = 0). This is the identity the E_5 pair proved
    by 400 residue certificates mod 20; symbolically it holds for every modulus p at once - the engine of the
    theta-block functional equation for the whole congruent family y² = x³ - n²x. -/
theorem quad_twisted_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ) (b : ZMod p) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) =
      (quadraticChar (ZMod p) b : ℂ) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ := by
  set χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero, zero_mul]
    have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp)
    have h := MulChar.sum_eq_zero_of_ne_one (χ := quadraticChar (ZMod p)) hne
    exact_mod_cast h
  · have hu : IsUnit b := Ne.isUnit hb
    have hg := gaussSum_mulShift χ ψ hu.unit
    -- gaussSum χ (mulShift ψ b) = χ⁻¹ b * gaussSum χ ψ; for a quadratic character χ⁻¹ = χ
    have hlhs : gaussSum χ (AddChar.mulShift ψ b) = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hχ, AddChar.mulShift_apply, mul_comm]
    rw [← hlhs]
    have hg' : (quadraticChar (ZMod p) b : ℂ) * gaussSum χ (AddChar.mulShift ψ b) = gaussSum χ ψ := by
      simpa [hχ] using hg
    have hsq : (quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ) = 1 := by
      have := quadraticChar_sq_one hb
      rw [sq] at this; exact_mod_cast this
    calc gaussSum χ (AddChar.mulShift ψ b)
        = ((quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ)) * gaussSum χ (AddChar.mulShift ψ b) := by
          rw [hsq, one_mul]
      _ = (quadraticChar (ZMod p) b : ℂ) * gaussSum χ ψ := by rw [mul_assoc, hg']

#print axioms quad_twisted_sum

/- /solve#3 step 15 /jspace: the frame break. The 2-D Gauss sum of chi(x²+y²) is NOT a new object: with t² = -1
(p ≡ 1 mod 4) the substitution x = (u+v)/2, y = t(v-u)/2 turns x²+y² into u·v, and the sum factors into two
quad_twisted_sum's. Numerically: 2404/2404 (a,b) at p = 5, 13, 29, 37 (jspace_gauss_check.py). -/
theorem norm_form_gauss (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + y ^ 2) : ℂ) * ψ (a * x + b * y) =
      (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun uv => (c * (uv.1 + uv.2), c * t * (uv.2 - uv.1))
      invFun := fun xy => (xy.1 + t * xy.2, xy.1 - t * xy.2)
      left_inv := fun uv => Prod.ext
        (by dsimp only; linear_combination uv.1 * hc - c * (uv.2 - uv.1) * ht)
        (by dsimp only; linear_combination uv.2 * hc + c * (uv.2 - uv.1) * ht)
      right_inv := fun xy => Prod.ext
        (by dsimp only; linear_combination xy.1 * hc)
        (by dsimp only; linear_combination xy.2 * hc + 2 * c * xy.2 * ht) }
  have key : ∀ u v : ZMod p,
      (quadraticChar (ZMod p) ((c * (u + v)) ^ 2 + (c * t * (v - u)) ^ 2) : ℂ) *
        ψ (a * (c * (u + v)) + b * (c * t * (v - u))) =
      ((quadraticChar (ZMod p) u : ℂ) * ψ (u * (c * (a - b * t)))) *
        ((quadraticChar (ZMod p) v : ℂ) * ψ (v * (c * (a + b * t)))) := by
    intro u v
    have hq : (c * (u + v)) ^ 2 + (c * t * (v - u)) ^ 2 = u * v := by
      linear_combination (2 * c + 1) * u * v * hc - c ^ 2 * (v - u) ^ 2 * ht
    have hl : a * (c * (u + v)) + b * (c * t * (v - u)) = u * (c * (a - b * t)) + v * (c * (a + b * t)) := by ring
    rw [hq, hl, map_mul, AddChar.map_add_eq_mul]
    push_cast
    ring
  rw [← Fintype.sum_prod_type', ← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, key]
  rw [← Finset.sum_mul_sum, quad_twisted_sum p hp2 ψ, quad_twisted_sum p hp2 ψ]
  have hab : c * (a - b * t) * (c * (a + b * t)) = c ^ 2 * (a ^ 2 + b ^ 2) := by
    linear_combination c ^ 2 * b ^ 2 * ht
  have hχ : (quadraticChar (ZMod p) (c * (a - b * t)) : ℂ) * (quadraticChar (ZMod p) (c * (a + b * t)) : ℂ) =
      (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) := by
    rw [← Int.cast_mul, ← map_mul, hab, map_mul, quadraticChar_sq_one' hc0, one_mul]
  linear_combination gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 * hχ

#print axioms norm_form_gauss

/- /solve#3 step 15: gauss_pointwise (the LAST sorry in the family kernel FE) attacked: G² = p evaluated for every
p ≡ 1 mod 4, the mod-n Gauss sum closed (= χ(a²+b²)·p), and the whole Jacobi-symbol algebra
(χ(4⁻²) = 1, χ_n(2) = -1, j²+k² = 2·((j²+k²)/2)) proved. OPEN only at crt_split: the CRT factorisation
Z/4n = Z/4 × Z/n of the residue sum (145/145 points at n = 5, 13, 29, jspace_gauss_check.py). -/
theorem gauss_sq_p (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) (ZMod.stdAddChar (N := p)) ^ 2 = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hne : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    obtain ⟨a0, ha0⟩ := quadraticChar_exists_neg_one hch
    have hu : IsUnit a0 := Ne.isUnit (by rintro rfl; simp at ha0)
    intro h
    have h2 := DFunLike.congr_fun h a0
    rw [MulChar.ringHomComp_apply, MulChar.one_apply hu, ha0] at h2
    norm_num at h2
  have hq : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [gaussSum_sq hne hq (ZMod.isPrimitive_stdAddChar p), MulChar.ringHomComp_apply,
    quadraticChar_neg_one hch, ZMod.card p, ZMod.χ₄_nat_one_mod_four hp4]
  simp

/-- the mod-n norm-form Gauss sum, evaluated: Σ χ(x²+y²) e((ax+by)/p) = χ(a²+b²)·p. -/
theorem norm_form_sum_p (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) (a b : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := p) (a * x + b * y) = (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) * p := by
  rw [norm_form_gauss p hp4 _ a b, gauss_sq_p p hp4]

/-- GAP (CRT): the residue sum mod 4n factors as (Z/4 part = 2 i^k) × (the Z/n norm-form sum at 4⁻¹·(k, j)). -/
theorem crt_split (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  sorry

/-- **gauss_pointwise from the CRT split** - real proof: norm-form sum, χ(4⁻²) = 1, Legendre = Jacobi,
J(2|n) = -1 for n ≡ 5 mod 8, multiplicativity. -/
theorem gauss_pointwise_v2 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  haveI : Fact n.Prime := ⟨hn.1⟩
  haveI : NeZero n := ⟨hn.1.ne_zero⟩
  have hch : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod n)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : ZMod n) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  rw [crt_split n hn.2 jk hev, norm_form_sum_p n (by omega)]
  have e : ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n)) ^ 2 + ((4 : ZMod n)⁻¹ * (jk.1 : ZMod n)) ^ 2 =
      ((4 : ZMod n)⁻¹) ^ 2 * (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) := by push_cast; ring
  rw [e, map_mul, quadraticChar_sq_one' h4, one_mul]
  have hJ : quadraticChar (ZMod n) (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) = jacobiSym (jk.1 ^ 2 + jk.2 ^ 2) n := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl
  have hs : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1 ^ 2 + jk.2 ^ 2 = 2 * ((jk.1 ^ 2 + jk.2 ^ 2) / 2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := hn.1.odd_of_ne_two (by omega)
  have h2n : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight n]
    simp [show n % 2 = 1 by omega, show n % 8 = 5 from hn.2]
  rw [hJ]
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left, h2n]
  push_cast
  ring

/-- **THE FAMILY KERNEL FE v7**: every prime n ≡ 5 mod 8; OPEN only at crt_split. -/
theorem fam_kernel_FE_v7 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m)
      (famG_even_of_parts n hn (fun jk h => gauss_pointwise_v2 n hn jk h) lattice_fiber' m),
    famF_closed_clean n hn m]

#print axioms gauss_sq_p
#print axioms norm_form_sum_p
#print axioms gauss_pointwise_v2
#print axioms fam_kernel_FE_v7

/- /solve#3 step 16 /thinkbigger: crt_split (the last sorry of the family kernel FE) attacked. PROVED: the phase
splits as e(Z/4)·e(Z·b/n) with 4b = 1 - n (b ≡ 4⁻¹ mod n), e(Z·b/n) is stdAddChar, famW is χ_n of the residue,
and the two normalized mod-4 classes (1,0),(3,2) give e(k/4) + e((2j+3k)/4) = 2 i^k. OPEN only at
famS_crt_reindex: the CRT bijection famS n ≃ {(1,0),(3,2)} × (Z/n)² (pure re-indexing of a finite sum). -/
theorem stdAddChar_int (n : ℕ) [NeZero n] (m : ℤ) :
    (ZMod.stdAddChar (N := n) (m : ZMod n) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / n) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]

theorem phase_split (n : ℕ) [Fact n.Prime] [NeZero n] (hn4 : n % 4 = 1) (X Y j k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y : ℝ) / (4 * n : ℕ)) * j) *
      Complex.exp (2 * Real.pi * Complex.I * ((X : ℝ) / (4 * n : ℕ)) * k) =
    Complex.exp (2 * Real.pi * Complex.I * ((Y * j + X * k : ℤ) : ℂ) / 4) *
      (ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (k : ZMod n) * (X : ZMod n) +
        (4 : ZMod n)⁻¹ * (j : ZMod n) * (Y : ZMod n)) : ℂ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 4 * b = 1 - n := ⟨(1 - n) / 4, by omega⟩
  have hb' : (b : ZMod n) = (4 : ZMod n)⁻¹ := by
    have h1 : (4 : ZMod n) * b = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) hb
      push_cast at this
      rw [this, ZMod.natCast_self, sub_zero]
    exact eq_inv_of_mul_eq_one_right h1
  rw [show (4 : ZMod n)⁻¹ * (k : ZMod n) * (X : ZMod n) + (4 : ZMod n)⁻¹ * (j : ZMod n) * (Y : ZMod n) =
      (((Y * j + X * k) * b : ℤ) : ZMod n) by push_cast; rw [hb']; ring, stdAddChar_int,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hbC : (b : ℂ) = (1 - n) / 4 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hb
    push_cast at this
    linear_combination this / 4
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  push_cast
  rw [hbC]
  field_simp
  ring

theorem mod4_value (j k : ℤ) (hev : (j + k) % 2 = 0) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4) = 2 * Complex.I ^ k := by
  have e1 : ∀ m : ℤ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 4) = Complex.I ^ m := fun m => by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / 4 = (m : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [e1 k, e1 (2 * j + 3 * k)]
  have h : Complex.I ^ (2 * j + 3 * k) = Complex.I ^ k := by
    rw [show 2 * j + 3 * k = k + 2 * (j + k) by ring, zpow_add₀ Complex.I_ne_zero, zpow_mul,
      show Complex.I ^ (2 : ℤ) = -1 by rw [zpow_two, Complex.I_mul_I],
      Even.neg_one_zpow (Int.even_iff.mpr hev), mul_one]
  rw [h]
  ring

theorem famW_chi (n : ℕ) [Fact n.Prime] (i : ℤ × ℤ) (hi : i ∈ famS n) :
    (famW n i : ℂ) = (quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) := by
  have hin : normdN i.1 i.2 := by unfold famS at hi; rw [Finset.mem_filter] at hi; exact hi.2
  unfold famW
  rw [if_pos hin, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym, Int.cast_add, Int.cast_pow]

/-- GAP (pure re-indexing): famS n ≃ {(1,0),(3,2)} × (Z/n)² by CRT; the mod-4 phase and the mod-n data split. -/
theorem famS_crt_reindex (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
    (G : ZMod n → ZMod n → ℂ) :
    ∑ i ∈ famS n, Complex.exp (2 * Real.pi * Complex.I * ((i.2 * j + i.1 * k : ℤ) : ℂ) / 4) *
      G (i.1 : ZMod n) (i.2 : ZMod n) =
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4)) *
      ∑ x : ZMod n, ∑ y : ZMod n, G x y := by
  sorry

/-- **crt_split from the re-indexing** - real proof. -/
theorem crt_split_v2 (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ)
    (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  have hn4 : n % 4 = 1 := by omega
  have hpt : ∀ i ∈ famS n, (famW n i : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2 * jk.1 + i.1 * jk.2 : ℤ) : ℂ) / 4) *
        ((quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) *
          ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * (i.1 : ZMod n) +
            (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * (i.2 : ZMod n))) := by
    intro i hi
    rw [famW_chi n i hi, phase_split n hn4 i.1 i.2 jk.1 jk.2]
    ring
  unfold gaussT
  rw [Finset.sum_congr rfl hpt,
    famS_crt_reindex n hn jk.1 jk.2 (fun x y => (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y)),
    mod4_value jk.1 jk.2 hev]

#print axioms stdAddChar_int
#print axioms phase_split
#print axioms mod4_value
#print axioms famW_chi
#print axioms crt_split_v2

/- /solve#3 step 16: famS_crt_reindex (the last sorry of the family kernel FE) attacked: fiberwise over
(Z/n)², each fiber = the two explicit CRT lifts L(z,r) = z.val + n·((r - z.val) mod 4), r ∈ {(1,0),(3,2)};
phase periodic mod 4. OPEN only at famS_fiber_pair (uniqueness of the lifts in [0,4n)). -/
def Llift (n : ℕ) (z : ZMod n) (r : ℤ) : ℤ := (z.val : ℤ) + n * ((r - z.val) % 4)

theorem Llift_cast (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : ((Llift n z r : ℤ) : ZMod n) = z := by
  unfold Llift
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem Llift_mod4 (n : ℕ) (hn4 : n % 4 = 1) (z : ZMod n) (r : ℤ) : Llift n z r % 4 = r % 4 := by
  unfold Llift
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 1 := ⟨(n : ℤ) / 4, by omega⟩
  rw [hm, show (z.val : ℤ) + (4 * m + 1) * ((r - z.val) % 4) =
      ((z.val : ℤ) + (r - z.val) % 4) + 4 * (m * ((r - z.val) % 4)) by ring, Int.add_mul_emod_self_left]
  omega

theorem phase4 (X Y j k a b : ℤ) (hX : X % 4 = a) (hY : Y % 4 = b) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y * j + X * k : ℤ) : ℂ) / 4) =
      Complex.exp (2 * Real.pi * Complex.I * ((b * j + a * k : ℤ) : ℂ) / 4) := by
  obtain ⟨u, hu⟩ : ∃ u, X = a + 4 * u := ⟨X / 4, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, Y = b + 4 * w := ⟨Y / 4, by omega⟩
  rw [hu, hw, show 2 * (Real.pi : ℂ) * Complex.I * ((((b + 4 * w) * j + (a + 4 * u) * k : ℤ)) : ℂ) / 4 =
      2 * Real.pi * Complex.I * ((b * j + a * k : ℤ) : ℂ) / 4 + ((w * j + u * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- GAP (finite, CRT uniqueness): over each (x,y) ∈ (Z/n)² the fiber of famS n is exactly the two lifts. -/
theorem famS_fiber_pair (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (x y : ZMod n) :
    (famS n).filter (fun i => ((i.1 : ZMod n), (i.2 : ZMod n)) = (x, y)) =
      {(Llift n x 1, Llift n y 0), (Llift n x 3, Llift n y 2)} := by
  sorry

/-- **famS_crt_reindex, real proof** from the fiber pair. -/
theorem famS_crt_reindex' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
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
  rw [famS_fiber_pair n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf

#print axioms Llift_cast
#print axioms Llift_mod4
#print axioms phase4
#print axioms famS_crt_reindex'

/- /solve#3 step 16: famS_fiber_pair attacked for real (CRT uniqueness of the lift in [0,4n)), and the whole
chain re-wired: crt_split_v3 -> gauss_pointwise_v3 -> fam_kernel_FE_v8 rest on famS_crt_reindex'. -/
theorem lift_eq (n : ℕ) [NeZero n] (hn4 : n % 4 = 1) (z : ZMod n) (r X : ℤ) (h0 : 0 ≤ X) (h1 : X < 4 * n)
    (hz : (X : ZMod n) = z) (hr : X % 4 = r % 4) : X = Llift n z r := by
  have hn0 : (0 : ℤ) < n := by have := NeZero.pos n; exact_mod_cast this
  have hv : (z.val : ℤ) = X % n := by rw [← hz, ZMod.val_intCast]
  have hX : X % n + n * (X / n) = X := by have := Int.mul_ediv_add_emod X n; linarith
  have hq0 : 0 ≤ X / n := Int.ediv_nonneg h0 hn0.le
  have hq4 : X / n < 4 := Int.ediv_lt_of_lt_mul hn0 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 1 := ⟨(n : ℤ) / 4, by omega⟩
  have key : X = X % n + X / n + 4 * (m * (X / n)) := by
    have hX' := hX
    rw [hm] at hX'
    rw [hm]
    linear_combination (-1 : ℤ) * hX'
  have hqr : (r - X % n) % 4 = X / n := by
    generalize X % (n : ℤ) = v at key ⊢
    generalize X / (n : ℤ) = q at key hq0 hq4 ⊢
    generalize m * q = P at key
    omega
  unfold Llift
  rw [hv, hqr]
  linarith [hX]

theorem Llift_range (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : 0 ≤ Llift n z r ∧ Llift n z r < 4 * n := by
  unfold Llift
  have hv : (z.val : ℤ) < n := by exact_mod_cast ZMod.val_lt z
  have hv0 : (0 : ℤ) ≤ z.val := by positivity
  have ht0 : 0 ≤ (r - z.val) % 4 := Int.emod_nonneg _ (by norm_num)
  have ht4 : (r - z.val) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **GAP CLOSED**: the fiber of famS n over (x,y) is exactly the two CRT lifts. -/
theorem famS_fiber_pair' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (x y : ZMod n) :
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

theorem famS_crt_reindex'' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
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
  rw [famS_fiber_pair' n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf

theorem crt_split_v3 (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ)
    (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  have hn4 : n % 4 = 1 := by omega
  have hpt : ∀ i ∈ famS n, (famW n i : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2 * jk.1 + i.1 * jk.2 : ℤ) : ℂ) / 4) *
        ((quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) *
          ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * (i.1 : ZMod n) +
            (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * (i.2 : ZMod n))) := by
    intro i hi
    rw [famW_chi n i hi, phase_split n hn4 i.1 i.2 jk.1 jk.2]
    ring
  unfold gaussT
  rw [Finset.sum_congr rfl hpt,
    famS_crt_reindex'' n hn jk.1 jk.2 (fun x y => (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y)),
    mod4_value jk.1 jk.2 hev]

theorem gauss_pointwise_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  haveI : Fact n.Prime := ⟨hn.1⟩
  haveI : NeZero n := ⟨hn.1.ne_zero⟩
  have hch : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod n)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : ZMod n) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  rw [crt_split_v3 n hn.2 jk hev, norm_form_sum_p n (by omega)]
  have e : ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n)) ^ 2 + ((4 : ZMod n)⁻¹ * (jk.1 : ZMod n)) ^ 2 =
      ((4 : ZMod n)⁻¹) ^ 2 * (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) := by push_cast; ring
  rw [e, map_mul, quadraticChar_sq_one' h4, one_mul]
  have hJ : quadraticChar (ZMod n) (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) = jacobiSym (jk.1 ^ 2 + jk.2 ^ 2) n := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl
  have hs : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1 ^ 2 + jk.2 ^ 2 = 2 * ((jk.1 ^ 2 + jk.2 ^ 2) / 2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := hn.1.odd_of_ne_two (by omega)
  have h2n : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight n]
    simp [show n % 2 = 1 by omega, show n % 8 = 5 from hn.2]
  rw [hJ]
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left, h2n]
  push_cast
  ring

/-- **THE FAMILY KERNEL FE v8** - every prime n ≡ 5 mod 8. -/
theorem fam_kernel_FE_v8 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m)
      (famG_even_of_parts n hn (fun jk h => gauss_pointwise_v3 n hn jk h) lattice_fiber' m),
    famF_closed_clean n hn m]

#print axioms lift_eq
#print axioms famS_fiber_pair'
#print axioms crt_split_v3
#print axioms gauss_pointwise_v3
#print axioms fam_kernel_FE_v8

/- /solve#3 step 17 /jspace: the NEXT conjunct of the family close (hser: the kernel's q-series IS the curve's
L-series). Frame break: no summability is needed anywhere - odd coefficients vanish (famF_closed_clean), so
the m-series is a re-indexed k-series by Function.Injective.tsum_eq (support ⊆ range), shifted by succ the
same way. Coefficient input = exactly the CLEAN peer facts: (EnQ n).LFunction k = χ_n(k)·E32.LFunction k
(En_family_coeff_sqfree) and E32.LFunction = hc (E32_LFunction_eq_hc), hc = hcQ. -/
theorem fam_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (L : ℕ → ℤ)
    (hcoef : ∀ k : ℕ, k ≠ 0 → (L k : ℂ) = (jacobiSym (k : ℤ) n : ℂ) * hcQ k) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, (L (k + 1) : ℂ) * Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  have hN : 0 < 4 * n := by have := hn.1.pos; omega
  rw [blockF_qseries _ _ _ hN hx]
  have hodd : ∀ m : ℕ, m % 2 = 1 → cFof (famS n) (famW n) (4 * n) m = 0 := by
    intro m hm
    rw [famF_closed_clean n hn m]
    unfold famH
    rw [if_neg (by omega)]
  have hzero : cFof (famS n) (famW n) (4 * n) 0 = 0 := by
    rw [famF_closed_clean n hn 0]
    unfold famH
    rw [if_pos (by norm_num)]
    simp [jacobiSym.zero_left hn.1.one_lt]
  set f : ℕ → ℂ := fun m => cFof (famS n) (famW n) (4 * n) m * Real.exp (-(Real.pi * m * x)) with hf
  have h2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hsupp2 : Function.support f ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso
      apply hm
      simp only [hf]
      rw [hodd (2 * k + 1) (by omega), zero_mul]
  rw [← h2.tsum_eq hsupp2]
  have hsupps : Function.support (fun k : ℕ => f (2 * k)) ⊆ Set.range Nat.succ := by
    intro k hk
    rcases k with _ | k
    · exfalso
      apply hk
      simp only [hf, mul_zero, Nat.cast_zero]
      rw [hzero, zero_mul]
    · exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupps, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  simp only [hf]
  rw [famF_closed_clean n hn, show 2 * Nat.succ k = 2 * (k + 1) from rfl]
  unfold famH
  rw [if_pos (by omega), show 2 * (k + 1) / 2 = k + 1 by omega, ← hcoef (k + 1) (by omega)]
  have hn0 : ((4 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

#print axioms fam_qseries_L

/- /solve#3 step 17: the q-series conjunct instantiated on the curve. hcE is the peer's hc VERBATIM
(e13close.lean:5857); its two hypotheses are VERBATIM the CLEAN peer theorems En_family_coeff_sqfree
(t3_r59.lean, χJ n m = jacobiSym m n) and E32_LFunction_eq_hc (e13close.lean:12076). -/
def hcE (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hcQ_eq_hcE (k : ℕ) : hcQ k = (hcE k : ℂ) := by
  rw [hcQ_eq_sum, hcE, Int.cast_sum]
  unfold Gset
  refine Finset.sum_congr (Finset.filter_congr (fun p _ => ?_)) (fun _ _ => rfl)
  unfold normdN
  tauto

/-- **THE KERNEL q-SERIES IS THE CURVE'S L-SERIES**, every prime n ≡ 5 mod 8: for any curve W whose
coefficients are χ_n·(E32 coefficients) and E32 coefficients = hc (both CLEAN peer theorems),
blockF(2(4n)²x) = (1/4n)·Σ_{k≥1} a_W(k)·e^{-2πkx}. -/
theorem En_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℂ) *
        Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  refine fam_qseries_L n hn (fun k => W.LFunction k) (fun k hk => ?_) hx
  rw [hW k hk, hE k, hcQ_eq_hcE]
  push_cast
  ring

#print axioms hcQ_eq_hcE
#print axioms En_qseries_L

/- /solve#3 step 18 /thinkbigger: the family's REAL kernel in the peer's EXACT interface (En_kernel_cert_gap /
En_kernel_head_gap conjuncts hFE + hser, verbatim syntax), every prime n ≡ 5 mod 8, one theorem. Real-valuedness
is free: all coefficients are real, so the complex series is ofReal of a real series (Complex.ofReal_tsum). -/
theorem En_real_kernel (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn.1.pos; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = ((-(M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]

#print axioms En_real_kernel

/- /solve#3 step 19 kbk r1: the DECAY conjunct (hdec) of En_kernel_head_gap for the family kernel, every n.
Any series with |b_k| ≤ (k+1)² decays like e^{-ax}: for x ≥ 1 each term is ≤ (k+1)² e^{-ak} e^{-ax}. -/
open Filter Asymptotics in
theorem series_decay (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) =O[atTop] (fun x => Real.exp (-a * x)) := by
  set r := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    exact h
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have S : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have h0 := summable_geometric_of_lt_one hr0 hr1
    refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
    simp only [pow_one]
    ring
  set C := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * r ^ k
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hg : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x)) (C * Real.exp (-a * x)) :=
    S.hasSum.mul_right _
  rw [Real.norm_eq_abs (Real.exp (-a * x)), abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded hg (fun k => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hrk : r ^ k = Real.exp ((k : ℝ) * (-a)) := by rw [hr, ← Real.exp_nat_mul]
  have he : Real.exp (-(a * (k + 1) * x)) ≤ r ^ k * Real.exp (-a * x) := by
    rw [hrk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hx)]
  calc |b k| * Real.exp (-(a * (k + 1) * x))
      ≤ ((k : ℝ) + 1) ^ 2 * (r ^ k * Real.exp (-a * x)) :=
        mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
    _ = ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x) := by ring

open Filter Asymptotics in
/-- **hdec for the family kernel**, every prime n ≡ 5 mod 8 (given the CLEAN peer bound |a_W(m)| ≤ m²). -/
theorem En_real_kernel_dec (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, -⟩ := En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, hM, hκ, hc, ha, hFE, ?_, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hdec := (series_decay _ hb _ ha).const_mul_left κ
  refine hdec.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hser x hx).symm

#print axioms series_decay
#print axioms En_real_kernel_dec

/- /solve#3 step 20 /thinkbigger: ContinuousOn closed in the same step as decay, and the family real kernel
packed with EVERY analytic conjunct of En_kernel_head_gap except Gr/Mellin + head certificate:
ContinuousOn, hFE, hdec, hser - every prime n ≡ 5 mod 8, one theorem. -/
theorem sum_sq_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h0 := summable_geometric_of_lt_one hr0 hr1
  refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
  simp only [pow_one]
  ring

theorem series_contOn (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  set r := Real.exp (-(a * (x / 2))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(a * (x / 2)) < 0 by nlinarith)
    rw [Real.exp_zero] at h
    exact h
  have hc : ContinuousOn (fun y : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * y))) (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun k => (by fun_prop : Continuous fun y : ℝ =>
      b k * Real.exp (-(a * (k + 1) * y))).continuousOn) (sum_sq_geom r hr0 hr1) (fun k y hy => ?_)
    have hy' : x / 2 < y := hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hrk : r ^ k = Real.exp ((k : ℝ) * (-(a * (x / 2)))) := by rw [hr, ← Real.exp_nat_mul]
    have he : Real.exp (-(a * (k + 1) * y)) ≤ r ^ k := by
      rw [hrk]
      apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hy'.le), mul_pos ha (show (0 : ℝ) < y by linarith)]
    exact mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

open Filter Asymptotics in
/-- **THE FAMILY REAL KERNEL, all analytic conjuncts but Gr/Mellin**: every prime n ≡ 5 mod 8. -/
theorem En_real_kernel_full (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, hFE, hdec, hser⟩ := En_real_kernel_dec n hn W E hW hE hL
  refine ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, ?_, hFE, hdec, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  exact (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)

#print axioms series_contOn
#print axioms En_real_kernel_full

/- /solve#3 En_hB (split with the main BSD session): the family completed L-function, uniform in n.
Port of the E13 lattice-Mellin chain (e13close.lean 14620-14880) from modulus 52 to N = 4n, weights χ_n.
Re s > 3/2 by summing over LATTICE POINTS (lattice_summable, E13Base), no coefficient bound. -/
section FamHB

/-- the twisted lattice summand of the family. -/
noncomputable def latn (n : ℕ) (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if normdN ab.1 ab.2 then ((jacobiSym (ab.1 ^ 2 + ab.2 ^ 2) n * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

theorem Gset_eq_filter (K : ℕ) : Gset K = (Fset K).filter (fun q => normdN q.1 q.2) := by
  ext p
  simp only [Finset.mem_filter, mem_Fset, mem_Gset]
  tauto

theorem latn_fiber (n : ℕ) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (s : ℂ) (m : ℕ) :
    ∑' b : (qNorm ⁻¹' {m} : Set (ℤ × ℤ)), latn n s b = LSeries.term (fun k => (W.LFunction k : ℂ)) s m := by
  rw [fiber_tsum_eq_sum m (latn n s)]
  have hpt : ∀ p ∈ Fset m, latn n s p =
      if normdN p.1 p.2 then ((jacobiSym (m : ℤ) n : ℂ) * (p.1 : ℂ)) / (m : ℂ) ^ s else 0 := by
    intro p hp
    rw [mem_Fset] at hp
    unfold latn
    split_ifs
    · rw [hp]; push_cast; ring
    · rfl
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, ← Gset_eq_filter, ← Finset.sum_div, ← Finset.mul_sum]
  rw [LSeries.term_def]
  split_ifs with hm
  · subst hm
    rw [show Gset 0 = ∅ by
      ext p; simp only [mem_Gset, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, -, -⟩, h2⟩
      have h2' : p.1 ^ 2 + p.2 ^ 2 = 0 := by simpa using h2
      have hp1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hp1
      omega]
    simp
  · congr 1
    have hc := hcQ_eq_sum m
    rw [hcQ_eq_hcE] at hc
    rw [hW m hm, hE m]
    push_cast
    rw [hc]

theorem lseries_latn (n : ℕ) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {s : ℂ} (hs : Summable (latn n s)) :
    LSeries (fun m => (W.LFunction m : ℂ)) s = ∑' ab, latn n s ab := by
  have h := hs.hasSum.tsum_fiberwise qNorm
  simp only [latn_fiber n W E hW hE] at h
  exact h.tsum_eq

/-! ### one scaled block at modulus N, generic in the residue class (r, q), r odd -/

theorem odd_lin_ne (N a r : ℤ) (hN : N % 2 = 0) (hr : r % 2 = 1) : N * a + r ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, N = 2 * k := ⟨N / 2, by omega⟩
  intro h
  rw [hk, mul_assoc] at h
  generalize k * a = P at h
  omega

theorem blkN_summable (N : ℤ) (hN : 0 < N) {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((N * mn.2 + r : ℤ) : ℝ)| /
      ((((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![N * mn.2 + r, N * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 : N * x.2 + r = N * y.2 + r := by simpa [f] using congrFun h 0
    have h1 : N * x.1 + q = N * y.1 + q := by simpa [f] using congrFun h 1
    exact Prod.ext (mul_left_cancel₀ hN.ne' (by linarith)) (mul_left_cancel₀ hN.ne' (by linarith))
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blkN_term_scale (N : ℤ) (hN : 0 < N) (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / N : ℝ) : ℂ) / ((Real.pi * ((N : ℝ) ^ 2 * (y / N) ^ 2 + (N : ℝ) ^ 2 * (x / N) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrw : Real.pi * ((N : ℝ) ^ 2 * (y / N) ^ 2 + (N : ℝ) ^ 2 * (x / N) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by
    field_simp
    ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  push_cast
  field_simp
  try ring

lemma blkN_norm_term (N : ℤ) (hN : 0 < N) (hNe : N % 2 = 0) (m a r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((a : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ /
        (Real.pi * ((N : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ) / N) ^ 2 + (N : ℝ) ^ 2 * ((a : ℝ) + (r : ℝ) / N) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / N *
        (|((N * a + r : ℤ) : ℝ)| / ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ (((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * ((N : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ) / N) ^ 2 + (N : ℝ) ^ 2 * ((a : ℝ) + (r : ℝ) / N) ^ 2) =
      Real.pi * ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) := by
    push_cast; field_simp; ring
  have habs : ‖(((a : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ = |((N * a + r : ℤ) : ℝ)| / N := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (a : ℝ) + (r : ℝ) / N = (N * a + r) / N by field_simp, abs_div, abs_of_pos hNr]
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  have hne : ((N * a + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast odd_lin_ne N a r hNe hr
  have hpos : 0 < (((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have h2 : ((((N * a + r : ℤ) : ℝ)) ^ 2 + (((N * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
    (Real.rpow_pos_of_pos hpos σ).ne'
  field_simp

/-- the block kernel at modulus N: evenKernel in y (shift q/N), oddKernel in x (shift r/N), both scaled by N². -/
noncomputable def blkKN (N : ℤ) (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2 * t) *
    oddKernel ((((r : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2 * t) : ℝ) : ℂ)

theorem blkN_mellin (N : ℤ) (hN : 0 < N) (hNe : N % 2 = 0) (r q : ℤ) (hr : r % 2 = 1) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((N * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkKN N r q) s) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / N : ℝ) : ℂ)‖ /
      (Real.pi * ((N : ℝ) ^ 2 * ((mn.1 : ℝ) + (q : ℝ) / N) ^ 2 +
        (N : ℝ) ^ 2 * ((mn.2 : ℝ) + (r : ℝ) / N) ^ 2)) ^ s.re := by
    have := ((blkN_summable N hN hs r q).mul_left (Real.pi ^ (-s.re) / N))
    refine this.congr fun mn => ?_
    rw [blkN_norm_term N hN hNe _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / N) ((r : ℝ) / N) ((N : ℝ) ^ 2) ((N : ℝ) ^ 2) (by positivity)
    (by positivity) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((N * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((N * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((N * mn.2 + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast odd_lin_ne N mn.2 r hNe hr
    positivity
  have key := blkN_term_scale N hN (((N * mn.2 + r : ℤ) : ℝ)) (((N * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / N) = ((N * mn.2 + r : ℤ) : ℝ) / N := by push_cast; field_simp
  have e2 : Real.pi * ((N : ℝ) ^ 2 * ((mn.1 : ℝ) + (q : ℝ) / N) ^ 2 +
      (N : ℝ) ^ 2 * (((N * mn.2 + r : ℤ) : ℝ) / N) ^ 2) =
      Real.pi * ((N : ℝ) ^ 2 * (((N * mn.1 + q : ℤ) : ℝ) / N) ^ 2 +
        (N : ℝ) ^ 2 * (((N * mn.2 + r : ℤ) : ℝ) / N) ^ 2) := by
    push_cast; field_simp
  rw [e1, e2, mul_div_assoc]

end FamHB

#print axioms latn_fiber
#print axioms lseries_latn
#print axioms blkN_mellin

/- En_hB part 2: the residue split over famS n at modulus N = 4n, the block sum, and the completed
L-function identity Lam_n · G_n = LSeries(W) on Re s > 3/2, every prime n ≡ 5 mod 8. -/
section FamHB2

theorem mem_famS (n : ℕ) (i : ℤ × ℤ) :
    i ∈ famS n ↔ (0 ≤ i.1 ∧ i.1 < 4 * (n : ℤ)) ∧ (0 ≤ i.2 ∧ i.2 < 4 * (n : ℤ)) ∧ normdN i.1 i.2 := by
  unfold famS
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkFn (n : ℕ) (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % (4 * (n : ℤ)), ab.2 % (4 * (n : ℤ))) = i then latn n s ab else 0

theorem latn_eq_sum (n : ℕ) (hn : 0 < n) (s : ℂ) (ab : ℤ × ℤ) :
    latn n s ab = ∑ i ∈ famS n, blkFn n s i ab := by
  unfold blkFn
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latn
    rw [if_neg]
    intro hN
    apply h
    have hN4 : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn
                                           linarith
    have hm := normdN_mod n hn _ _ hN
    push_cast at hm
    rw [mem_famS]
    exact ⟨⟨Int.emod_nonneg _ hN4.ne', Int.emod_lt_of_pos _ hN4⟩,
      ⟨Int.emod_nonneg _ hN4.ne', Int.emod_lt_of_pos _ hN4⟩, hm⟩

theorem latn_block (n : ℕ) (s : ℂ) (r q : ℤ) (a m : ℤ) :
    latn n s (4 * (n : ℤ) * a + r, 4 * (n : ℤ) * m + q) = (famW n (r, q) : ℂ) *
      ((((4 * (n : ℤ) * a + r : ℤ) : ℝ) : ℂ) /
        (((((4 * (n : ℤ) * a + r : ℤ) : ℝ)) ^ 2 + (((4 * (n : ℤ) * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : normdN (4 * (n : ℤ) * a + r) (4 * (n : ℤ) * m + q) ↔ normdN r q := by
    unfold normdN
    rw [show 4 * (n : ℤ) * a = 4 * ((n : ℤ) * a) by ring, show 4 * (n : ℤ) * m = 4 * ((n : ℤ) * m) by ring]
    generalize (n : ℤ) * a = P
    generalize (n : ℤ) * m = Q
    omega
  have hchi : jacobiSym ((4 * (n : ℤ) * a + r) ^ 2 + (4 * (n : ℤ) * m + q) ^ 2) n = jacobiSym (r ^ 2 + q ^ 2) n := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (r ^ 2 + q ^ 2)]
    congr 1
    rw [show (4 * (n : ℤ) * a + r) ^ 2 + (4 * (n : ℤ) * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + (n : ℤ) * (16 * n * a ^ 2 + 8 * a * r + 16 * n * m ^ 2 + 8 * m * q) by ring,
      Int.add_mul_emod_self_left]
  unfold latn famW
  simp only
  by_cases h : normdN r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkFn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ)
    (hi : i ∈ famS n) :
    HasSum (blkFn n s i) ((famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_famS] at hi
  obtain ⟨hr, hq, hNd⟩ := hi
  simp only at hr hq hNd ⊢
  set N : ℤ := 4 * (n : ℤ) with hNdef
  have hN : 0 < N := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                        rw [hNdef]; linarith
  have hNe : N % 2 = 0 := by rw [hNdef]; omega
  have hr2 : r % 2 = 1 := hNd.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by simpa using hNc) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (N * mn.2 + r, N * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hN.ne' (by linarith [h.2])) (mul_left_cancel₀ hN.ne' (by linarith [h.1]))
  have hoff : ∀ ab ∉ Set.range e, blkFn n s (r, q) ab = 0 := by
    intro ab hab
    unfold blkFn
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / N, ab.1 / N), ?_⟩
    have h1 := Int.mul_ediv_add_emod ab.1 N
    have h2 := Int.mul_ediv_add_emod ab.2 N
    refine Prod.ext ?_ ?_
    · show N * (ab.1 / N) + r = ab.1
      rw [← hrq.1]; exact h1
    · show N * (ab.2 / N) + q = ab.2
      rw [← hrq.2]; exact h2
  rw [← he.hasSum_iff hoff]
  have hB := ((blkN_mellin N hN hNe r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (famW n (r, q) : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkFn n s (r, q) (N * mn.2 + r, N * mn.1 + q) = _
  unfold blkFn
  have hm1 : (N * mn.2 + r) % N = r := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  have hm2 : (N * mn.1 + q) % N = q := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq.1 hq.2]
  rw [if_pos (by rw [hm1, hm2]), latn_block n s r q mn.2 mn.1]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem latn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latn n s) (∑ i ∈ famS n, (famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkFn_hasSum n hn hs i hi)
  rw [show latn n s = fun ab => _ from funext (fun ab => latn_eq_sum n hn.1.pos s ab)]
  exact h

/-- the family completed L-function: a weighted sum of famS-many scaled CM pairs (blockLambda, E13Base). -/
noncomputable def LamN (n : ℕ) (hn : 0 < n) (s : ℂ) : ℂ :=
  blockLambda (famS n) (fun i => (famW n i : ℂ))
    (fun i => ((((i.2 : ℝ) / ((4 * (n : ℤ) : ℤ) : ℝ) : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / ((4 * (n : ℤ) : ℤ) : ℝ) : ℝ)) : UnitAddCircle))
    (((4 * (n : ℤ) : ℤ) : ℝ) ^ 2) (((4 * (n : ℤ) : ℤ) : ℝ) ^ 2)
    (by have : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; positivity
        positivity)
    (by have : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; positivity
        positivity) s

theorem LamN_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (LamN n hn) :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem LamN_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    LamN n hn s = ∑ i ∈ famS n, (famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s := by
  unfold LamN blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def GN (n : ℕ) (s : ℂ) : ℂ := ((4 * (n : ℤ) : ℤ) : ℂ) * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem GN_differentiable (n : ℕ) : Differentiable ℂ (GN n) :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem GN_one_ne_zero (n : ℕ) (hn : 0 < n) : GN n 1 ≠ 0 := by
  unfold GN
  refine mul_ne_zero ?_ (Gnorm_one_ne_zero _)
  have : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn
                                     linarith
  exact_mod_cast this.ne'

/-- **En_hB, uniform in n**: the family completed L-function times an entire normalizer IS the curve's
L-series on Re s > 3/2, for every prime n ≡ 5 mod 8 (coefficient inputs = CLEAN peer theorems). -/
theorem En_hB (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {s : ℂ} (hs : 3 / 2 < s.re) :
    LamN n hn.1.pos s * GN n s = LSeries (fun m => (W.LFunction m : ℂ)) s := by
  have H := latn_hasSum n hn hs
  rw [lseries_latn n W E hW hE H.summable, H.tsum_eq, LamN_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact hq h.1
  have hN : ((4 * (n : ℤ) : ℤ) : ℂ) ≠ 0 := by
    have : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                                       linarith
    exact_mod_cast this.ne'
  unfold GN Gnorm
  rw [hexp, Complex.cpow_neg]
  field_simp

end FamHB2

#print axioms latn_block
#print axioms blkFn_hasSum
#print axioms LamN_eq
#print axioms En_hB

/- En_hB part 3: the Mellin bridge blockF ↦ (N²)^s · LamN, and THE FAMILY ANALYTIC PACKAGE: every analytic
conjunct of En_kernel_head_gap (Fr, M, κ, c, d, Gr with ContinuousOn, hFE, hdec, hser, Gr entire, Gr 1 ≠ 0,
Mellin(Fr)·Gr = LSeries on Re s > 3/2), every prime n ≡ 5 mod 8. -/
section FamHB3
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem fam_mc_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem blkKN_mc (N : ℤ) (hN : 0 < N) (r q : ℤ) (s : ℂ) : MellinConvergent (blkKN N r q) s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  exact fam_mc_of_zero (cmFEPairS ((((q : ℝ) / N : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / N : ℝ)) : UnitAddCircle) ((N : ℝ) ^ 2) ((N : ℝ) ^ 2) hN2 hN2) rfl rfl s

theorem famN_mellin_sum (n : ℕ) (hn : 0 < n) (s : ℂ) :
    mellin (fun t => ∑ i ∈ famS n, (famW n i : ℂ) * blkKN (4 * (n : ℤ)) i.1 i.2 t) s = LamN n hn s := by
  have hN : (0 : ℤ) < 4 * (n : ℤ) := by omega
  rw [LamN_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (blkKN_mc (4 * (n : ℤ)) hN i.1 i.2 s).const_smul (famW n i : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

theorem blockF_scale (n : ℕ) (t : ℝ) :
    blockF (famS n) (famW n) (4 * n) ((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 * t) =
      ∑ i ∈ famS n, (famW n i : ℂ) * blkKN (4 * (n : ℤ)) i.1 i.2 t := by
  unfold blockF blkKN
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring_nf

theorem blockF_mellin (n : ℕ) (hn : 0 < n) (s : ℂ) :
    mellin (blockF (famS n) (famW n) (4 * n)) s =
      (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s * LamN n hn s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have h := mellin_comp_mul_left (blockF (famS n) (famW n) (4 * n)) s hpos
  simp only [blockF_scale] at h
  rw [famN_mellin_sum n hn s, smul_eq_mul] at h
  have h4 : (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s * (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

/-- **THE FAMILY ANALYTIC PACKAGE** - every analytic conjunct of En_kernel_head_gap, every prime n ≡ 5 mod 8. -/
theorem En_analytic_package (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, key⟩ := En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hcont : ContinuousOn Fr (Set.Ioi 0) :=
    (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)
  have hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-(c / Real.sqrt M) * x)) := by
    refine ((series_decay _ hb _ ha).const_mul_left κ).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hser x hx).symm
  set A : ℂ := (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hApos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hApos.ne'
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, fun s => A ^ (-s) * GN n s, hM, hκ, hc, ha, hcont, hFE, hdec, hser,
    (differentiable_id.neg.const_cpow (Or.inl hA0)).mul (GN_differentiable n), ?_, ?_⟩
  · refine mul_ne_zero ?_ (GN_one_ne_zero n hn.1.pos)
    rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
  · intro s hs
    have hmel : mellin (fun x => (Fr x : ℂ)) s = mellin (blockF (famS n) (famW n) (4 * n)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only
      rw [key t ht]
    rw [hmel, blockF_mellin n hn.1.pos s]
    have hc1 : A ^ s * A ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ hA0]; simp
    show A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s) = _root_.LSeries (fun m => ((W.LFunction m : ℤ) : ℂ)) s
    calc A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s)
        = (A ^ s * A ^ (-s)) * (LamN n hn.1.pos s * GN n s) := by ring
      _ = _ := by rw [hc1, one_mul, En_hB n hn W E hW hE hs]

end FamHB3

#print axioms blockF_mellin
#print axioms En_analytic_package
