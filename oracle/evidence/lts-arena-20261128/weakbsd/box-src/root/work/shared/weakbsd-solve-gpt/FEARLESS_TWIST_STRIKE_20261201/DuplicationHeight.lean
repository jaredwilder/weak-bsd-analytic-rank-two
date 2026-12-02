import DuplicationResultant
/-! Explicit rational duplication height distortion for congruent curves. -/
namespace FearlessHeight
open Height
set_option maxHeartbeats 10000000

noncomputable def K (n:ℕ) : ℝ := 64*(n:ℝ)^8

theorem K_pos (n:ℕ) (hn:0<n) : 0<K n := by unfold K; positivity

theorem natAbs_real (z:ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
  calc
    _ = ((z.natAbs:ℤ):ℝ) := by norm_num
    _ = ((|z|:ℤ):ℝ) := by rw [Int.natCast_natAbs]
    _ = _ := by push_cast; rfl

theorem rational_duplication_height (n:ℕ) (hn:0<n) (x:ℚ)
    (hden:4*x*(x^2-(n:ℚ)^2)≠0) :
    |logHeight₁ ((x^2+(n:ℚ)^2)^2/(4*x*(x^2-(n:ℚ)^2))) -
      4*logHeight₁ x|≤Real.log (K n) := by
  let a := x.num
  let b := (x.den:ℤ)
  let A := (a^2+(n:ℤ)^2*b^2)^2
  let B := 4*a*b*(a^2-(n:ℤ)^2*b^2)
  let y := (x^2+(n:ℚ)^2)^2/(4*x*(x^2-(n:ℚ)^2))
  have hb : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast x.den_nz
  have hx : (a:ℚ)/(b:ℚ)=x := Rat.num_div_den x
  have hB : B≠0 := by
    intro hz
    apply hden
    rw [←hx]
    have hh : (B:ℚ)=0 := by exact_mod_cast hz
    unfold B at hh
    push_cast at hh
    field_simp [hb]
    have he : (b:ℚ)*(4*(a:ℚ)*((a:ℚ)^2-(b:ℚ)^2*(n:ℚ)^2))=0 := by linear_combination hh
    have he' := (mul_eq_zero.mp he).resolve_left hb
    simpa [mul_comm,mul_left_comm,mul_assoc] using he'
  have hy : y=Rat.divInt A B := by
    rw [Rat.divInt_eq_div]
    unfold y A B
    push_cast
    rw [←hx]
    have hh : (4*(a:ℚ)*(b:ℚ)*((a:ℚ)^2-(n:ℚ)^2*(b:ℚ)^2))≠0 := by
      exact_mod_cast hB
    field_simp [hb,hh]
  obtain ⟨d,hA,hB'⟩ := Rat.num_den_mk hB hy
  have hd : d≠0 := by intro hz; rw [hz,zero_mul] at hB'; exact hB hB'
  have hdiv : d∣64*(n:ℤ)^8 :=
    duplication_common_divisor a b n d (Rat.isCoprime_num_den x)
      ⟨y.num,hA⟩ ⟨(y.den:ℤ),hB'⟩
  let M : ℝ := max (x.num.natAbs:ℝ) (x.den:ℝ)
  let T : ℝ := max (y.num.natAbs:ℝ) (y.den:ℝ)
  let U : ℝ := max (A.natAbs:ℝ) (B.natAbs:ℝ)
  have hM : 0<M := lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
  have hT : 0<T := lt_of_lt_of_le (by exact_mod_cast y.den_pos) (le_max_right _ _)
  have hdpos : (0:ℝ)<d.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hd
  have hd1 : (1:ℝ)≤d.natAbs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_pos.mpr hd).ne'
  have hdK : (d.natAbs:ℝ)≤K n := by
    have hh := Nat.le_of_dvd (show 0<(64*(n:ℤ)^8).natAbs by apply Int.natAbs_pos.mpr; positivity) (Int.natAbs_dvd_natAbs.mpr hdiv)
    have hK : ((64*(n:ℤ)^8).natAbs:ℝ)=K n := by
      rw [natAbs_real,abs_of_nonneg (by positivity)]
      push_cast
      rfl
    rw [←hK]
    exact_mod_cast hh
  have hU : U=(d.natAbs:ℝ)*T := by
    unfold U T
    rw [hA,hB',Int.natAbs_mul,Int.natAbs_mul]
    simp only [Int.natAbs_natCast,Nat.cast_mul]
    rcases le_total (y.num.natAbs:ℝ) (y.den:ℝ) with h|h
    · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hdpos.le)]
    · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hdpos.le)]
  have hna : (1:ℝ)≤n := by exact_mod_cast hn
  have hMa : |(a:ℝ)|≤M := by rw [←natAbs_real]; exact le_max_left _ _
  have hMb : |(b:ℝ)|≤M := by
    rw [←natAbs_real]
    simp [b,M,le_max_right]
  have hApos : 0≤(A:ℝ) := by unfold A; push_cast; positivity
  have hAr : (A:ℝ)=((a:ℝ)^2+(n:ℝ)^2*(b:ℝ)^2)^2 := by unfold A; push_cast; rfl
  have hBr : (B:ℝ)=4*(a:ℝ)*(b:ℝ)*((a:ℝ)^2-(n:ℝ)^2*(b:ℝ)^2) := by unfold B; push_cast; rfl
  have hM4 : M^4≤U := by
    have h1 : M^2≤(a:ℝ)^2+(n:ℝ)^2*(b:ℝ)^2 := by
      unfold M
      rcases le_total (x.num.natAbs:ℝ) (x.den:ℝ) with h|h
      · rw [max_eq_right h]
        have hn2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
        have hbn : (b:ℝ)=(x.den:ℝ) := by simp [b]
        rw [←hbn]
        nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sq_nonneg (b:ℝ)),sq_nonneg (a:ℝ)]
      · rw [max_eq_left h,natAbs_real,sq_abs]
        dsimp [a]
        nlinarith [sq_nonneg (n:ℝ),mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (b:ℝ))]
    have h2 := pow_le_pow_left₀ (sq_nonneg M) h1 2
    rw [←pow_mul] at h2
    calc
      _ ≤ (A:ℝ) := by rw [hAr]; simpa using h2
      _ ≤ U := by unfold U; rw [natAbs_real,abs_of_nonneg hApos]; exact le_max_left _ _
  have hAupper : |(A:ℝ)|≤K n*M^4 := by
    rw [abs_of_nonneg hApos,hAr]
    have ha2 := pow_le_pow_left₀ (abs_nonneg _) hMa 2
    have hb2 := pow_le_pow_left₀ (abs_nonneg _) hMb 2
    rw [sq_abs] at ha2 hb2
    have hh : (a:ℝ)^2+(n:ℝ)^2*(b:ℝ)^2≤(1+(n:ℝ)^2)*M^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg (n:ℝ))]
    calc
      _ ≤ ((1+(n:ℝ)^2)*M^2)^2 := pow_le_pow_left₀ (by positivity) hh 2
      _ ≤ K n*M^4 := by
        have hn2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
        have h1 : (1+(n:ℝ)^2)^2≤4*(n:ℝ)^4 := by
          have hh := pow_le_pow_left₀ (by positivity : 0≤1+(n:ℝ)^2)
            (show 1+(n:ℝ)^2≤2*(n:ℝ)^2 by linarith) 2
          nlinarith
        have hn4 : (n:ℝ)^4≤(n:ℝ)^8 := pow_le_pow_right₀ hna (by decide)
        rw [mul_pow,←pow_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold K
        linarith
  have hBupper : |(B:ℝ)|≤K n*M^4 := by
    rw [hBr,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    have ha2 := pow_le_pow_left₀ (abs_nonneg _) hMa 2
    have hb2 := pow_le_pow_left₀ (abs_nonneg _) hMb 2
    rw [sq_abs] at ha2 hb2
    have hh : |(a:ℝ)^2-(n:ℝ)^2*(b:ℝ)^2|≤(1+(n:ℝ)^2)*M^2 := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg (n:ℝ))]
    calc
      _ ≤ 4*M*M*((1+(n:ℝ)^2)*M^2) := by
        gcongr
      _ = (4*(1+(n:ℝ)^2))*M^4 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hn2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
        have hn8 : (n:ℝ)^2≤(n:ℝ)^8 := pow_le_pow_right₀ hna (by decide)
        unfold K
        linarith
  have hUK : U≤K n*M^4 := by unfold U; simp only [natAbs_real]; exact max_le hAupper hBupper
  have hlow : M^4≤K n*T := hM4.trans (hU ▸ mul_le_mul_of_nonneg_right hdK hT.le)
  have hhigh : T≤K n*M^4 := (show T≤U by rw [hU]; nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hT.le]).trans hUK
  have hlog1 := Real.strictMonoOn_log.monotoneOn (show M^4∈Set.Ioi 0 by exact pow_pos hM _)
    (show K n*T∈Set.Ioi 0 by exact mul_pos (K_pos n hn) hT) hlow
  have hlog2 := Real.strictMonoOn_log.monotoneOn (show T∈Set.Ioi 0 by exact hT)
    (show K n*M^4∈Set.Ioi 0 by exact mul_pos (K_pos n hn) (pow_pos hM _)) hhigh
  rw [Real.log_mul (K_pos n hn).ne' hT.ne',Real.log_pow] at hlog1
  rw [Real.log_mul (K_pos n hn).ne' (pow_ne_zero _ hM.ne'),Real.log_pow] at hlog2
  change |logHeight₁ y-4*logHeight₁ x|≤Real.log (K n)
  rw [Rat.logHeight₁_eq_log_max,Rat.logHeight₁_eq_log_max,Nat.cast_max,Nat.cast_max]
  change |Real.log T-4*Real.log M|≤Real.log (K n)
  apply abs_le.mpr
  push_cast at hlog1 hlog2
  constructor <;> linarith

#print axioms rational_duplication_height
end FearlessHeight
