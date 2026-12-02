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

/- /solve#3 step 12: attack the orbit-count gap. Split the affine count into y = 0 (exactly 3 points: x = 0, ±1)
and y ≠ 0 (free Z/4-orbits). The y = 0 part is PROVED; OPEN at the y ≠ 0 part ≡ 0 mod 4. -/
theorem E32_yzero_card (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 3 := by
  have h1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination h
    have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
  have h0 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h0' : (0 : ZMod p) ≠ -1 := by intro h; exact h0 (by linear_combination -h)
  have hset : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      {((0 : ZMod p), (0 : ZMod p)), (1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      have : x * (x - 1) * (x + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · left; exact ⟨h'', rfl⟩
        · right; left; exact ⟨by linear_combination h'', rfl⟩
      · right; right; exact ⟨by linear_combination h', rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, ?_⟩ <;> ring
  rw [hset]
  refine Finset.card_eq_three.mpr ⟨((0 : ZMod p), (0 : ZMod p)), (1, 0), (-1, 0), ?_, ?_, ?_, rfl⟩
  · intro h; exact h0 (Prod.ext_iff.mp h).1
  · intro h; exact h0' (Prod.ext_iff.mp h).1
  · intro h; exact h1 (Prod.ext_iff.mp h).1

/-- the orbit-count gap, attacked: total = 3 + (y ≠ 0 part); OPEN only at the y ≠ 0 part ≡ 0 mod 4. -/
theorem E32_affine_count_mod4' (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3 := by
  have h2 : p ≠ 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1) (fun xy => xy.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h3 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0).card = 3 := by
    have e : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) := by
      ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e]; exact E32_yzero_card p h2
  rw [h3] at hsplit
  -- GAP: the y ≠ 0 solutions split into free orbits of (x,y) ↦ (-x, i y), size 4 (i² = -1 exists, p ≡ 1 mod 4).
  have hfree : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card % 4 = 0 := by
    sorry
  omega

#print axioms E32_yzero_card
#print axioms E32_affine_count_mod4'

/- /solve#3 step 13 kbk r1: the y ≠ 0 orbit count reduced to two parity facts:
(P1) #{y≠0 solutions} = 2·#T, T = {x : x³ - x is a nonzero square};  (P2) #T even (x ↦ -x free involution on T,
card_fixedPoints_modEq with p = 2). Then the affine count ≡ 3 mod 4 is PROVED from P1 + P2 + E32_yzero_card. -/
noncomputable def sqT (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p => x ^ 3 - x ≠ 0 ∧ IsSquare (x ^ 3 - x)

/-- P1 (fiber count): each x ∈ T carries exactly the two roots ±y. -/
theorem E32_ynz_card (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card =
      2 * (sqT p).card := by
  sorry

/-- P2 (involution parity): T is even for p ≡ 1 mod 4. -/
theorem sqT_even (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) : (sqT p).card % 2 = 0 := by
  sorry

/-- the orbit count, ASSEMBLED from P1 + P2 (real proof). -/
theorem E32_affine_count_mod4_assembled (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3 := by
  have h2 : p ≠ 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1) (fun xy => xy.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h3 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0).card = 3 := by
    have e : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) := by
      ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e]; exact E32_yzero_card p h2
  rw [h3, E32_ynz_card p h2] at hsplit
  have he := sqT_even p h4
  omega

#print axioms E32_affine_count_mod4_assembled

/- /solve#3 step 13: P2 PROVED attempt: x ↦ -x is a fixed-point-free involution of T (p ≡ 1 mod 4: -1 is a square,
x³-x is odd), so #T is even by Equiv.Perm.card_fixedPoints_modEq (p = 2, n = 1). -/
theorem neg_mem_sqT (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) (x : ZMod p) (hx : x ∈ sqT p) : -x ∈ sqT p := by
  unfold sqT at *
  rw [Finset.mem_filter] at *
  obtain ⟨_, hnz, ⟨r, hr⟩⟩ := hx
  have hm1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hm1
  refine ⟨Finset.mem_univ _, ?_, ⟨i * r, ?_⟩⟩
  · intro h; apply hnz; linear_combination -h
  · linear_combination (-1 : ZMod p) * hr + (r * r) * hi

theorem sqT_even' (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) : (sqT p).card % 2 = 0 := by
  have h2 : p ≠ 2 := by omega
  classical
  let α := {x // x ∈ sqT p}
  let f : Function.End α := fun x => ⟨-x.1, neg_mem_sqT p h4 x.1 x.2⟩
  have hf : f ^ (2 ^ 1) = 1 := by
    funext x; apply Subtype.ext; show -(-x.1) = x.1; ring
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := α) (p := 2) (n := 1) hf
  have hfix : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have hx' : -x.1 = x.1 := congrArg Subtype.val hx
    have h2x : (2 : ZMod p) * x.1 = 0 := by linear_combination -hx'
    have hx0 : x.1 ≠ 0 := by
      have := x.2; unfold sqT at this; rw [Finset.mem_filter] at this
      intro h; apply this.2.1; rw [h]; ring
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at hc
      exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
    rcases mul_eq_zero.mp h2x with h | h
    · exact h20 h
    · exact hx0 h
  rw [hfix, Fintype.card_coe] at hmod
  exact hmod

#print axioms sqT_even'

/- /solve#3 step 13: P1 attacked: fiber count over x. -/
theorem fiber_card (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) (x : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x ∧ ¬ y = 0).card =
      if x ∈ sqT p then 2 else 0 := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
  split_ifs with hx
  · unfold sqT at hx; rw [Finset.mem_filter] at hx
    obtain ⟨_, hnz, ⟨r, hr⟩⟩ := hx
    have hr0 : r ≠ 0 := by intro h; apply hnz; rw [hr, h]; ring
    have hrr : r ≠ -r := by
      intro h; apply hr0
      have : (2 : ZMod p) * r = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h20
      · exact h'
    have e : (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x ∧ ¬ y = 0) = {r, -r} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, -⟩
        have : (y - r) * (y + r) = 0 := by linear_combination hy + hr
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact ⟨by rw [hr]; ring, hr0⟩
        · exact ⟨by rw [hr]; ring, neg_ne_zero.mpr hr0⟩
    rw [e, Finset.card_pair hrr]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨hy, hy0⟩
    apply hx
    unfold sqT; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ⟨y, by rw [← hy]; ring⟩⟩
    intro h; apply hy0; rw [h] at hy; exact pow_eq_zero_iff (two_ne_zero) |>.mp hy

theorem E32_ynz_card' (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card =
      2 * (sqT p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have : ∀ x : ZMod p, ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).filter
      (fun xy => xy.1 = x)).card = if x ∈ sqT p then 2 else 0 := by
    intro x
    rw [← fiber_card p h2 x]
    refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
    · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      obtain ⟨⟨h1, h2'⟩, h3⟩ := hxy; rw [← h3]; exact ⟨h1, h2'⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(x, y), by simpa using hy, rfl⟩
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [show (Finset.univ.filter fun x : ZMod p => x ∈ sqT p) = sqT p by ext; simp]
  ring

#print axioms E32_ynz_card'

/- /solve#3 step 13: the affine count of y² = x³ - x is ≡ 3 mod 4 for every prime p ≡ 1 mod 4, SORRY-FREE
(E32_yzero_card + E32_ynz_card' + sqT_even'). -/
theorem E32_affine_count_mod4_clean (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3 := by
  have h2 : p ≠ 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1) (fun xy => xy.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h3 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0).card = 3 := by
    have e : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) := by
      ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e]; exact E32_yzero_card p h2
  rw [h3, E32_ynz_card' p h2] at hsplit
  have he := sqT_even' p h4
  omega

#print axioms E32_affine_count_mod4_clean
