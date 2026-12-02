import ActualPointMap
/-! Genuine Eichler primitive of the actual Hasse-Weil Fourier function.
No modularity or rationality asserted. -/
namespace FearlessGeometry
open Complex Filter Set Metric FearlessJensen
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def primitive (E:WeierstrassCurve ℚ) (q:ℂ) : ℂ :=
  ∑' k:ℕ, A E k / ((k:ℂ)+1) * q^(k+1)

theorem term_deriv (E:WeierstrassCurve ℚ) (k:ℕ) (q:ℂ) :
    HasDerivAt (fun z:ℂ=>A E k / ((k:ℂ)+1) * z^(k+1)) (A E k*q^k) q := by
  have hn : (k:ℂ)+1≠0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have h := (hasDerivAt_pow (k+1) q).const_mul (A E k/((k:ℂ)+1))
  have he : A E k / ((k:ℂ)+1) * ((k+1:ℕ):ℂ) * q^k = A E k*q^k := by
    push_cast
    field_simp [hn]
  simpa only [Nat.add_sub_cancel,←mul_assoc,he] using h

theorem primitive_deriv (E:WeierstrassCurve ℚ) (q:ℂ) (hq:‖q‖<1) :
    HasDerivAt (primitive E) (D E q) q := by
  let r := (‖q‖+1)/2
  have hr : 0<r := by dsimp [r]; linarith [norm_nonneg q]
  have hr1 : r<1 := by dsimp [r]; linarith
  have hqr : ‖q‖<r := by dsimp [r]; linarith
  unfold primitive D
  apply hasDerivAt_tsum_of_isPreconnected (u:=fun k:ℕ=>2*((k:ℝ)+1)*r^k)
    (t:=ball (0:ℂ) r) (y₀:=0)
    (g:=fun k z=>A E k / ((k:ℂ)+1) * z^(k+1))
    (g':=fun k z=>A E k*z^k)
    (majorant_summable r hr.le hr1) isOpen_ball (convex_ball _ _).isPreconnected
  · intro k z _
    exact term_deriv E k z
  · intro k z hz
    have hz' : ‖z‖≤r := (mem_ball_zero_iff.mp hz).le
    rw [norm_mul,norm_pow]
    exact mul_le_mul (A_norm E k) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (by positivity)
  · simpa [mem_ball,dist_zero_right] using hr
  · simp
  · exact mem_ball_zero_iff.mpr hqr

noncomputable def qlog (E:WeierstrassCurve ℚ) (z:ℂ) : ℂ :=
  primitive E (Function.Periodic.qParam 1 z)

theorem qparam_deriv (z:ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2*Real.pi*I*Function.Periodic.qParam 1 z) z := by
  unfold Function.Periodic.qParam
  have h := (Complex.hasDerivAt_exp (2*Real.pi*I*z/1)).comp z
    (((hasDerivAt_id z).const_mul (2*Real.pi*I)).div_const 1)
  simp only [id_eq,div_one,mul_one] at h ⊢
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using h

theorem qlog_deriv (E:WeierstrassCurve ℚ) (z:ℂ) (hz:0<z.im) :
    HasDerivAt (qlog E) (2*Real.pi*I*FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 z)) z := by
  have hq := Function.Periodic.norm_qParam_lt_one (h:=1) (by norm_num) hz
  have hh := (primitive_deriv E _ hq).comp z (qparam_deriv z)
  rw [disk_factor E _ hq]
  unfold qlog
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using hh

theorem qlog_period_one (E:WeierstrassCurve ℚ) (z:ℂ) :
    qlog E (z+1)=qlog E z := by
  unfold qlog
  congr 1
  unfold Function.Periodic.qParam
  push_cast
  rw [show 2*Real.pi*I*(z+1)/1=2*Real.pi*I*z/1+2*Real.pi*I by ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

#print axioms primitive_deriv
#print axioms qlog_deriv
#print axioms qlog_period_one
end FearlessGeometry
