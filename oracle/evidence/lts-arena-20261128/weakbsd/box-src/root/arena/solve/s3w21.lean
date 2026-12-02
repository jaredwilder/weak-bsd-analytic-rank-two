import FormalConjectures.Millennium.BSD

/-! /solve run 3 step 4 (/thinkbigger): stop proving ring identities, build the DESCENT FRAME itself.
A minus-Fermat solution exists ⇒ a minimal one (least |x|) exists. This is the induction spine every
branch of the descent plugs into. -/

def FermatMinus (x y z : ℤ) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

def FermatMinus.Minimal (x y z : ℤ) : Prop :=
  FermatMinus x y z ∧ ∀ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 → x.natAbs ≤ x1.natAbs

theorem FermatMinus.exists_minimal {x y z : ℤ} (h : FermatMinus x y z) :
    ∃ x0 y0 z0, FermatMinus.Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := {n | ∃ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 ∧ x1.natAbs = n}
  have hS : S.Nonempty := ⟨x.natAbs, x, y, z, h, rfl⟩
  obtain ⟨x0, y0, z0, h0, hx0⟩ := Nat.sInf_mem hS
  refine ⟨x0, y0, z0, h0, fun x1 y1 z1 h1 => ?_⟩
  rw [hx0]
  exact Nat.sInf_le ⟨x1, y1, z1, h1, rfl⟩

/-- The close of the descent, stated: no minimal solution exists ⇒ no solution at all. -/
theorem not_fermatMinus_of_no_minimal (hno : ∀ x y z, ¬ FermatMinus.Minimal x y z)
    {x y z : ℤ} : ¬ FermatMinus x y z := fun h => by
  obtain ⟨a, b, c, hm⟩ := FermatMinus.exists_minimal h
  exact hno a b c hm

/-! /solve run 3 step 5 (/jspace): descent rung 1 - a minimal solution is coprime. -/
theorem FermatMinus.coprime_of_minimal {x y z : ℤ} (hm : FermatMinus.Minimal x y z) :
    Int.gcd x y = 1 := by
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hne
  have hp : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx
  have hn1 : 1 < Int.gcd x y := by omega
  obtain ⟨a, hax⟩ := Int.gcd_dvd_left x y
  obtain ⟨b, hby⟩ := Int.gcd_dvd_right x y
  generalize hdef : ((Int.gcd x y : ℕ) : ℤ) = d at hax hby
  have hd1 : 1 < d := by rw [← hdef]; exact_mod_cast hn1
  have hd0 : 0 < d := by omega
  subst hax hby
  have h4 : (d ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ : d ^ 2 ∣ z := (Int.pow_dvd_pow_iff two_ne_zero).1 h4
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb : b ≠ 0 := by rintro rfl; simp at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hz
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero _ hd0.ne'
  have hsol : a ^ 4 - b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ hd4
    linear_combination h
  have hle := hmin a b c ⟨ha, hb, hc, hsol⟩
  rw [Int.natAbs_mul] at hle
  have hdn : 1 < d.natAbs := by omega
  have han : 0 < a.natAbs := Int.natAbs_pos.2 ha
  nlinarith

/-! /solve run 3 step 7 kbk round 1: the triple (y², z, x²) of a coprime minus-Fermat solution is
PRIMITIVE - gcd(y², z) = 1 - the exact hypothesis PythagoreanTriple.coprime_classification' needs. -/

theorem minus_fermat_primitive {x y z : ℤ} (hc : Int.gcd x y = 1) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    Int.gcd (y ^ 2) z = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hc ⊢
  have h1 : IsCoprime (y ^ 2) (x ^ 4) := (hc.symm.pow (m := 2) (n := 4))
  have h2 : IsCoprime (y ^ 2) (x ^ 4 + y ^ 2 * (-(y ^ 2))) := h1.add_mul_left_right _
  have h3 : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination h
  rw [h3] at h2
  exact IsCoprime.of_mul_right_left (by simpa [sq] using h2)

/-! /solve run 3 step 8 (/thinkbigger): the DESCENT STEP itself, branch y odd. Mathlib's coprime
classification on the primitive triple (y², z, x²) gives m, n with y² = m² - n², x² = m² + n², and then
(xy)² = m⁴ - n⁴: a NEW minus-Fermat solution (m, n, xy). -/

theorem minus_fermat_descend_y_odd {x y z : ℤ} (hc : Int.gcd (y ^ 2) z = 1)
    (hy : y ^ 2 % 2 = 1) (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, y ^ 2 = m ^ 2 - n ^ 2 ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      m ^ 4 - n ^ 4 = (x * y) ^ 2 := by
  have hp : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  obtain ⟨m, n, h1, -, h3, -⟩ := hp.coprime_classification' hc hy hpos
  refine ⟨m, n, h1, h3, ?_⟩
  have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
  rw [this, h1, h3]; ring

/-! /solve run 3 step 9 (/jspace): the size measure question from step 8 RESOLVED - |x| works.
x² = m² + n² with n ≠ 0 forces m² < x², hence |m| < |x|. And n = 0 is impossible because it gives
z = 0. So the y-odd descent strictly shrinks |x|. -/

theorem descent_size {x m n : ℤ} (h3 : x ^ 2 = m ^ 2 + n ^ 2) (hn : n ≠ 0) :
    m.natAbs < x.natAbs := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hlt : m ^ 2 < x ^ 2 := by linarith
  by_contra hc
  push_neg at hc
  have hle : (x.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by
    have := Nat.pow_le_pow_left hc 2
    exact_mod_cast this
  rw [Int.natAbs_sq, Int.natAbs_sq] at hle
  linarith

theorem descent_n_ne_zero {x y z m n : ℤ} (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2)
    (h1 : y ^ 2 = m ^ 2 - n ^ 2) (h3 : x ^ 2 = m ^ 2 + n ^ 2) : n ≠ 0 := by
  rintro rfl
  have hx : x ^ 4 = (m ^ 2) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h3]; ring
  have hy : y ^ 4 = (m ^ 2) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h1]; ring
  have : z ^ 2 = 0 := by rw [← h, hx, hy]; ring
  exact hz (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! /solve run 3 step 10 (/thinkbigger): the y-odd branch ASSEMBLED - a minimal minus-Fermat solution
cannot have y odd. -/
theorem FermatMinus.minimal_y_even {x y z : ℤ} (hm : FermatMinus.Minimal x y z) : y % 2 = 0 := by
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hodd
  have hy1 : y % 2 = 1 := by omega
  have hy2 : y ^ 2 % 2 = 1 := by
    have : Odd y := Int.odd_iff.mpr hy1
    exact Int.odd_iff.mp (this.pow)
  obtain ⟨m, n, h1, h3, h4⟩ :=
    minus_fermat_descend_y_odd (minus_fermat_primitive hc h) hy2 hx h
  have hn := descent_n_ne_zero hz h h1 h3
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg n]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hle := hmin m n (x * y) ⟨hm0, hn, hxy, h4⟩
  have hlt := descent_size h3 hn
  omega

/-! /solve run 3 step 11 (/impossible): the y-even wall. Rung: classify (z, y², x²) with z odd. -/

theorem minus_fermat_classify_y_even {x y z : ℤ} (hc : Int.gcd z (y ^ 2) = 1) (hz : z % 2 = 1)
    (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, z = m ^ 2 - n ^ 2 ∧ y ^ 2 = 2 * m * n ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      Int.gcd m n = 1 ∧ ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧ 0 ≤ m := by
  have hp : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  exact hp.coprime_classification' hc hz hpos


/-! /solve run 3 step 13 kbk round 1: the FIRST square split of the y-even branch.
y = 2w, m = 2k, y² = 2mn, gcd(m,n) = 1, k,n ≥ 0  ⟹  k = a², n = b². -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

theorem first_split {w k n : ℤ} (h : (2 * w) ^ 2 = 2 * (2 * k) * n)
    (hg : Int.gcd (2 * k) n = 1) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    (∃ a : ℤ, k = a ^ 2) ∧ ∃ b : ℤ, n = b ^ 2 := by
  have hkn : k * n = w ^ 2 := by linarith [h]
  have hg' : Int.gcd k n = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one] at hg ⊢
    exact IsCoprime.of_mul_left_right hg
  exact ⟨sq_of_coprime_nonneg hg' hkn hk,
    sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg') (by rw [mul_comm]; exact hkn) hn⟩

/-! /solve run 3 step 14 (/thinkbigger): the SECOND triple of the y-even branch, classified.
x² = b⁴ + 4a⁴ with b odd, gcd(b², 2a²) = 1  ⟹  a² = pq, b² = p² - q², x = p² + q². -/

theorem second_triple {a b x : ℤ} (h : x ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (hx : 0 < x) :
    ∃ p q : ℤ, b ^ 2 = p ^ 2 - q ^ 2 ∧ a ^ 2 = p * q ∧ x = p ^ 2 + q ^ 2 ∧
      Int.gcd p q = 1 ∧ 0 ≤ p := by
  have hp : PythagoreanTriple (b ^ 2) (2 * a ^ 2) x := by
    unfold PythagoreanTriple; linear_combination -h
  obtain ⟨p, q, h1, h2, h3, hg, -, hp0⟩ := hp.coprime_classification' hc hb hx
  exact ⟨p, q, h1, by linarith, h3, hg, hp0⟩

/-! /solve run 3 step 15 (/jspace): the y-even branch's final rungs. p·q = a², coprime, nonneg ⟹
p = r², q = s²; then b² = r⁴ - s⁴ (a NEW minus-Fermat solution) and x = r⁴ + s⁴ forces |r| < |x|. -/

theorem final_descent {a b x p q : ℤ} (h1 : b ^ 2 = p ^ 2 - q ^ 2) (h2 : a ^ 2 = p * q)
    (h3 : x = p ^ 2 + q ^ 2) (hg : Int.gcd p q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ r s : ℤ, r ^ 4 - s ^ 4 = b ^ 2 ∧ x = r ^ 4 + s ^ 4 := by
  obtain ⟨r, hr⟩ := sq_of_coprime_nonneg hg h2.symm hp
  obtain ⟨s, hs⟩ := sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg)
    (by rw [mul_comm]; exact h2.symm) hq
  refine ⟨r, s, ?_, ?_⟩
  · rw [h1, hr, hs]; ring
  · rw [h3, hr, hs]; ring

theorem final_size {r s x : ℤ} (hx : x = r ^ 4 + s ^ 4) (hs : s ≠ 0) :
    r.natAbs < x.natAbs := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hr : |r| ≤ r ^ 4 := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |r| := Int.one_le_abs h
      have : |r| ^ 4 = r ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
      have h4 : |r| ^ 1 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rw [pow_one, this] at h4; exact h4
  have : |r| < |x| := by
    rw [abs_of_pos (by rw [hx]; positivity : (0:ℤ) < x)]; linarith
  zify; exact this

/-! /solve run 3 step 16 (/thinkbigger): the y-even branch ASSEMBLED, and the full theorem. -/

theorem core_step {X a b : ℤ} (hX : 0 < X) (h : X ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (ha : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ r s : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ r ^ 4 - s ^ 4 = b ^ 2 ∧ r.natAbs < X.natAbs := by
  obtain ⟨p, q, h1, h2, h3, hg, hp⟩ := second_triple h hc hb hX
  have ha2 : 0 < a ^ 2 := by positivity
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp with hp' | hp'
    · rw [← hp'] at h2; simp at h2; exact absurd h2 ha
    · exact hp'
  have hq : 0 ≤ q := by nlinarith
  obtain ⟨r, s, hrs, hX'⟩ := final_descent h1 h2 h3 hg hp hq
  have hs : s ≠ 0 := by
    rintro rfl
    have hb2 : X = b ^ 2 := by rw [hX', ← hrs]; ring
    have : 4 * a ^ 4 = 0 := by rw [hb2] at h; linarith
    have ha4 : a ^ 4 = 0 := by linarith
    exact ha (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 ha4)
  have hr : r ≠ 0 := by
    rintro rfl
    have : b ^ 2 + s ^ 4 = 0 := by linarith
    have : 0 < b ^ 2 := by positivity
    nlinarith [pow_two_nonneg (s ^ 2)]
  exact ⟨r, s, hr, hs, hrs, final_size hX' hs⟩

theorem FermatMinus.no_minimal (x y z : ℤ) : ¬ FermatMinus.Minimal x y z := by
  intro hm
  have hye := FermatMinus.minimal_y_even hm
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  -- x odd
  have hxo : x % 2 = 1 := by
    by_contra hxe
    have h2x : (2:ℤ) ∣ x := by omega
    have h2y : (2:ℤ) ∣ y := by omega
    have := Int.dvd_gcd h2x h2y
    rw [hc] at this; norm_num at this
  -- z odd
  have hzo : z % 2 = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
    by_contra hze
    obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h2
    generalize (i : ZMod 2) = a at h2
    generalize (j : ZMod 2) = b at h2
    generalize (k : ZMod 2) = c at h2
    revert a b c; decide
  have hcz : Int.gcd z (y ^ 2) = 1 := by
    rw [Int.gcd_comm]; exact minus_fermat_primitive hc h
  obtain ⟨m, n, -, hy2, hx2, hmn, hpar, hm0⟩ := minus_fermat_classify_y_even hcz hzo hx h
  have hy2pos : 0 < y ^ 2 := by positivity
  have hmpos : 0 < m := by
    rcases eq_or_lt_of_le hm0 with h' | h'
    · rw [← h'] at hy2; linarith
    · exact h'
  have hnpos : 0 < n := by nlinarith
  obtain ⟨w, rfl⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
  set X : ℤ := |x| with hXdef
  have hXpos : 0 < X := abs_pos.mpr hx
  have hXsq : X ^ 2 = x ^ 2 := sq_abs x
  have hXabs : X.natAbs = x.natAbs := Int.natAbs_abs x
  rcases hpar with ⟨hme, hno⟩ | ⟨hmo, hne⟩
  · -- m even
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2 hmn (by omega) hnpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hmpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hnpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    have hcc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hcc hno ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega
  · -- n even
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hy2' : (2 * w) ^ 2 = 2 * (2 * k) * m := by rw [hy2]; ring
    have hg' : Int.gcd (2 * k) m = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2' hg' (by omega) hmpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hnpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hmpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hmn hmo ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega

/-- **Fermat's right-triangle theorem** (minus-sign Fermat): x⁴ - y⁴ = z² has no solution in
nonzero integers. Mathlib has the plus sign (`not_fermat_42`); this is the minus sign. -/
theorem not_fermat_42_minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := fun h =>
  not_fermatMinus_of_no_minimal (fun a b c => FermatMinus.no_minimal a b c) ⟨hx, hy, hz, h⟩

theorem rat_sq_int_is_int (r : ℚ) (n : ℤ) (h : r ^ 2 = n) : ∃ m : ℤ, (m : ℚ) = r := by
  have h1 : (r ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast n
  rw [Rat.den_pow] at h1
  have hden : r.den = 1 := by
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  exact ⟨r.num, (Rat.den_eq_one_iff r).1 hden⟩

/-! /solve run 3 step 18 (/thinkbigger): the RATIONAL minus-Fermat quartic has only c = 0.
a⁴ - 1 = c² over ℚ  ⟹  c = 0. (Clear denominators with a = num/den, then not_fermat_42_minus.) -/
theorem rat_quartic_minus (a c : ℚ) (h : a ^ 4 - 1 = c ^ 2) : c = 0 := by
  by_contra hc
  set A : ℤ := a.num
  set D : ℤ := (a.den : ℤ)
  have hD : (D : ℚ) ≠ 0 := by simp [D]
  have ha : a = (A : ℚ) / D := (Rat.num_div_den a).symm
  have hkey : ((A : ℚ) ^ 4 - (D : ℚ) ^ 4) = (c * (D : ℚ) ^ 2) ^ 2 := by
    rw [ha] at h; field_simp at h; linear_combination h
  obtain ⟨m, hm⟩ := rat_sq_int_is_int (c * (D : ℚ) ^ 2) (A ^ 4 - D ^ 4) (by rw [← hkey]; push_cast; ring)
  have hint : A ^ 4 - D ^ 4 = m ^ 2 := by
    have : ((A ^ 4 - D ^ 4 : ℤ) : ℚ) = ((m ^ 2 : ℤ) : ℚ) := by push_cast; rw [hm, ← hkey]
    exact_mod_cast this
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; push_cast at hm
    exact hc (by have := hm.symm; rcases mul_eq_zero.1 this with h1 | h1; exact h1; exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hD)
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0] at hint
    have : (0:ℤ) ≤ m ^ 2 := sq_nonneg m
    have : 0 < D ^ 4 := by positivity
    linarith
  have hD0 : D ≠ 0 := by exact_mod_cast hD
  exact not_fermat_42_minus hA0 hD0 hm0 hint


theorem doubling_squares (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - x) :
    ((x ^ 2 + 1) / (2 * y)) ^ 4 - 1 =
      ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1) / (4 * y ^ 2)) ^ 2 := by
  have h2y : (2 * y) ≠ 0 := by positivity
  field_simp
  have : (2 * y) ^ 4 = 16 * (x ^ 3 - x) ^ 2 := by rw [mul_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]; ring
  nlinarith [this, h, sq_nonneg y]

/-! kbk round 1/5: no rational square equals 2, and every rational point of 32a has y = 0. -/
theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hs : Real.sqrt 2 = ((|r| : ℚ) : ℝ) := by
    rw [show (2:ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, hs.symm⟩

theorem E32_rat_point_y_eq_zero (x y : ℚ) (h : y ^ 2 = x ^ 3 - x) : y = 0 := by
  by_contra hy
  have hc := rat_quartic_minus _ _ (doubling_squares x y hy h)
  have h4 : (4 * y ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · rcases mul_eq_zero.1 hc with h1 | h1
    · exact rat_sq_ne_two (x - 1) (by linear_combination h1)
    · exact rat_sq_ne_two (x + 1) (by linear_combination h1)
  · exact h4 hc

/-! /solve run 3 step 20 (/thinkbigger): RANK 0 of 32a in Mathlib's own Point group. -/
namespace E32R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem neg_eq_self (P : E.Point) : -P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hy : y = 0 := by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      exact E32_rat_point_y_eq_zero x y (by linear_combination he)
    subst hy
    rw [Point.neg_some]
    congr 1
    simp [E, WeierstrassCurve.Affine.negY]

theorem two_smul_eq_zero (P : E.Point) : (2 : ℤ) • P = 0 := by
  rw [two_zsmul]
  nth_rewrite 2 [← neg_eq_self P]
  exact add_neg_cancel P

attribute [local instance] EllipticCurveRank.mordell_weil

/-- **Rank 0 of 32a** in Mathlib's own Point group, the quantity in the arena's WeakBSD. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  exact ⟨2, two_ne_zero, two_smul_eq_zero P⟩
end E32R


/-! /solve run 3 step 21 (/winner): the CLOSE for 32a, with only the analytic half left as hypotheses.
The rank half is DISCHARGED (rank_zero). WeakBSD for y² = x³ - x follows from any continuation L of
its L-series with L nonvanishing-order 0 at s = 1. -/
open WeierstrassCurve.Affine HasseWeil in
theorem E32_weakBSD_of_analytic (L : ℂ → ℂ) (hL : HasMeromorphicContinuation E32R.E L)
    (h1 : meromorphicOrderAt L 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine ⟨L, hL, ?_⟩
  rw [h1, E32R.rank_zero]; rfl

#print axioms E32_weakBSD_of_analytic
