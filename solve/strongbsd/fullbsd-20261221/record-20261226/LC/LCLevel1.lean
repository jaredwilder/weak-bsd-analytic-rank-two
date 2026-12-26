import OAI.NumberTheory.Transcendence.Proofs.JointPeriods

/-! LCLevel1 (615217b5, cowboy ride volley 21): A NEWFORM IS A FRICKE EIGENFUNCTION AT ONE LEVEL ONLY.
If f | W_N = ε f and f | W_M = ε' f with |ε| = |ε'| = 1 and N ≠ M, then f vanishes on the whole imaginary axis.
Reason: with F the Eichler integral, each Fricke relation gives F(i/(N y)) = ε F(i y) + symbol(S) (library
primitive_move; the cocycle of W_N is symbol(S) for every N). Two levels give ε F(i y) = ε' F(i (N/M) y), so
|F(i y)| = |F(i λ^n y)| with λ = N/M > 1, and F → 0 at the cusp. So F = 0 on the axis and f = F'/(2πi) = 0 there.
Use: a curve's newform has a non-vanishing log-moment on the axis (volley 19), so its two levels (the library's
atlas level and the newform's own level) are equal. -/

namespace FullBSDQ.LCLevel

open OAI.NumberTheory.Transcendence.MixedTate.Modular
open UpperHalfPlane Filter Topology

/-- The point i·y of the upper half-plane (junk for y ≤ 0). -/
noncomputable def ax (y : ℝ) : UpperHalfPlane := ofComplex (Complex.I * (y : ℂ))

theorem ax_coe {y : ℝ} (hy : 0 < y) : ((ax y : UpperHalfPlane) : ℂ) = Complex.I * (y : ℂ) := by
  have hi : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  rw [ax, ofComplex_apply_of_im_pos hi]

theorem ax_im {y : ℝ} (hy : 0 < y) : (ax y).im = y := by
  have h : (ax y).im = ((ax y : UpperHalfPlane) : ℂ).im := rfl
  rw [h, ax_coe hy]
  simp

/-- One Fricke relation on the imaginary axis. -/
theorem fricke_axis (f : Newform) (N : ℕ) (hN : 0 < N) (ε : ℂ)
    (hW : fricke N (f : UpperHalfPlane → ℂ) = ε • (f : UpperHalfPlane → ℂ)) {y : ℝ} (hy : 0 < y) :
    ePrimitive (f : UpperHalfPlane → ℂ) (ax (1 / ((N : ℝ) * y))) =
      ε * ePrimitive (f : UpperHalfPlane → ℂ) (ax y) + symbol ModularGroup.S f := by
  have hgl : Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := Newform.global f
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy' : 0 < 1 / ((N : ℝ) * y) := by positivity
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt : toReal (W N) • ax y = ax (1 / ((N : ℝ) * y)) := by
    apply UpperHalfPlane.ext
    rw [smul_W hN, ax_coe hy, ax_coe hy']
    have hden : (N : ℂ) * (Complex.I * (y : ℂ)) ≠ 0 :=
      mul_ne_zero hN0 (mul_ne_zero Complex.I_ne_zero hy0)
    rw [div_eq_iff hden]
    have hcast : (((1 / ((N : ℝ) * y) : ℝ)) : ℂ) = 1 / ((N : ℂ) * (y : ℂ)) := by
      first
        | (push_cast; done)
        | (push_cast; ring)
    rw [hcast]
    have h1 : ((N : ℂ) * (y : ℂ)) * (1 / ((N : ℂ) * (y : ℂ))) = 1 :=
      mul_one_div_cancel (mul_ne_zero hN0 hy0)
    calc (-1 : ℂ) = (Complex.I * Complex.I) * (((N : ℂ) * (y : ℂ)) * (1 / ((N : ℂ) * (y : ℂ)))) := by
          rw [h1, Complex.I_mul_I, mul_one]
      _ = Complex.I * (1 / ((N : ℂ) * (y : ℂ))) * ((N : ℂ) * (Complex.I * (y : ℂ))) := by ring
  have hmove := hgl.primitive_move (pos_W hN) (ax y)
  rw [hpt] at hmove
  have hsl : SlashAction.map (2 : ℤ) (W N) (f : UpperHalfPlane → ℂ) = ε • (f : UpperHalfPlane → ℂ) := hW
  have hposQ : (0 : ℚ) < (N : ℚ) * 1 := by simpa using (Nat.cast_pos.mpr hN : (0 : ℚ) < N)
  have hV : eConst (Vmat N) (SlashAction.map (2 : ℤ) (qsl ModularGroup.S) (f : UpperHalfPlane → ℂ)) = 0 :=
    (hgl.slash _).eConst_B hposQ 0
  have hc : eConst (W N) (f : UpperHalfPlane → ℂ) = symbol ModularGroup.S f := by
    rw [W_eq hN, hgl.eConst_mul (pos_qsl _), hV, zero_add]
    rfl
  rw [hsl, map_smul, Pi.smul_apply, smul_eq_mul, hc] at hmove
  exact hmove

/-- Two Fricke relations: ε F(i y) = ε' F(i (N/M) y). -/
theorem two_levels (f : Newform) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (ε ε' : ℂ)
    (hWN : fricke N (f : UpperHalfPlane → ℂ) = ε • (f : UpperHalfPlane → ℂ))
    (hWM : fricke M (f : UpperHalfPlane → ℂ) = ε' • (f : UpperHalfPlane → ℂ)) {y : ℝ} (hy : 0 < y) :
    ε * ePrimitive (f : UpperHalfPlane → ℂ) (ax y) =
      ε' * ePrimitive (f : UpperHalfPlane → ℂ) (ax ((N : ℝ) * y / M)) := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy2 : 0 < (N : ℝ) * y / M := by positivity
  have hA := fricke_axis f N hN ε hWN hy
  have hB := fricke_axis f M hM ε' hWM hy2
  have e : 1 / ((M : ℝ) * ((N : ℝ) * y / M)) = 1 / ((N : ℝ) * y) := by
    field_simp
  rw [e] at hB
  have h := hA.symm.trans hB
  linear_combination h

/-- If N > M the Eichler integral vanishes on the imaginary axis. -/
theorem F_axis_zero_of_gt (f : Newform) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (ε ε' : ℂ)
    (hε : ‖ε‖ = 1) (hε' : ‖ε'‖ = 1)
    (hWN : fricke N (f : UpperHalfPlane → ℂ) = ε • (f : UpperHalfPlane → ℂ))
    (hWM : fricke M (f : UpperHalfPlane → ℂ) = ε' • (f : UpperHalfPlane → ℂ)) (hlt : M < N)
    {y : ℝ} (hy : 0 < y) : ePrimitive (f : UpperHalfPlane → ℂ) (ax y) = 0 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set lam : ℝ := (N : ℝ) / M with hlam
  have hlam1 : 1 < lam := by
    rw [hlam, one_lt_div hMR]
    exact_mod_cast hlt
  have hlam0 : 0 < lam := by linarith
  have hstep : ∀ t : ℝ, 0 < t → ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax t)‖ =
      ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax (lam * t))‖ := by
    intro t ht
    have h := two_levels f N M hN hM ε ε' hWN hWM ht
    have e : (N : ℝ) * t / M = lam * t := by
      rw [hlam]
      ring
    rw [e] at h
    have hn := congrArg norm h
    rw [norm_mul, norm_mul, hε, hε', one_mul, one_mul] at hn
    exact hn
  have hiter : ∀ n : ℕ, ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax y)‖ =
      ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax (lam ^ n * y))‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : lam ^ (n + 1) * y = lam * (lam ^ n * y) := by ring
      rw [e, ← hstep (lam ^ n * y) (by positivity)]
      exact ih
  have hinf : Tendsto (fun n : ℕ => ePrimitive (f : UpperHalfPlane → ℂ) (ax (lam ^ n * y))) atTop (𝓝 0) := by
    have hgl : Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := Newform.global f
    refine hgl.primitive.infinity.comp ?_
    rw [atImInfty, tendsto_comap_iff]
    have him : (UpperHalfPlane.im ∘ fun n : ℕ => ax (lam ^ n * y)) = fun n : ℕ => lam ^ n * y := by
      funext n
      exact ax_im (by positivity)
    rw [him]
    exact (tendsto_pow_atTop_atTop_of_one_lt hlam1).atTop_mul_const hy
  have hnorm : Tendsto (fun n : ℕ => ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax (lam ^ n * y))‖) atTop (𝓝 0) := by
    simpa using hinf.norm
  have hconst : Tendsto (fun _ : ℕ => ‖ePrimitive (f : UpperHalfPlane → ℂ) (ax y)‖) atTop (𝓝 0) :=
    hnorm.congr (fun n => (hiter n).symm)
  have h0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact norm_eq_zero.mp h0

/-- If the Eichler integral vanishes on the imaginary axis, so does the form. -/
theorem f_axis_zero_of_F (f : Newform)
    (hF : ∀ t : ℝ, 0 < t → ePrimitive (f : UpperHalfPlane → ℂ) (ax t) = 0) {y : ℝ} (hy : 0 < y) :
    (f : UpperHalfPlane → ℂ) (ax y) = 0 := by
  have hgl : Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := Newform.global f
  have hd := hgl.primitive.deriv (ax y)
  rw [ax_coe hy] at hd
  have hinner : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).const_mul Complex.I
  have hcomp := HasDerivAt.comp (y : ℂ) hd hinner
  have hreal := hcomp.comp_ofReal
  have hzero : (fun t : ℝ => ((ePrimitive (f : UpperHalfPlane → ℂ) ∘ ofComplex) ∘
      fun w : ℂ => Complex.I * w) (t : ℂ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact hF t ht
  have hconst := (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hzero
  have huniq := hreal.unique hconst
  have hτ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rcases mul_eq_zero.mp huniq with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hτ
    · exact h'
  · exact absurd h Complex.I_ne_zero

/-- A NEWFORM IS A FRICKE EIGENFUNCTION AT ONE LEVEL ONLY, unless it vanishes on the imaginary axis. -/
theorem f_axis_zero_of_two_levels (f : Newform) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (ε ε' : ℂ)
    (hε : ‖ε‖ = 1) (hε' : ‖ε'‖ = 1)
    (hWN : fricke N (f : UpperHalfPlane → ℂ) = ε • (f : UpperHalfPlane → ℂ))
    (hWM : fricke M (f : UpperHalfPlane → ℂ) = ε' • (f : UpperHalfPlane → ℂ)) (hne : N ≠ M) :
    ∀ y : ℝ, 0 < y → (f : UpperHalfPlane → ℂ) (ax y) = 0 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact fun y hy => f_axis_zero_of_F f
      (fun t ht => F_axis_zero_of_gt f M N hM hN ε' ε hε' hε hWM hWN h ht) hy
  · exact fun y hy => f_axis_zero_of_F f
      (fun t ht => F_axis_zero_of_gt f N M hN hM ε ε' hε hε' hWN hWM h ht) hy

end FullBSDQ.LCLevel

#print axioms FullBSDQ.LCLevel.f_axis_zero_of_two_levels
