import SymEuler
/-! Genuine symmetric-square reciprocal roots and a polynomial local
coefficient envelope. Adapted from the audited Hasse power series proof. -/
namespace FearlessSymAnalytic
open Complex PowerSeries CowboySymSquare Campaign3Inverse FearlessGlobalRecurrence
set_option maxHeartbeats 10000000
noncomputable def geom (a:ℂ) : PowerSeries ℂ := PowerSeries.mk (a ^ ·)
theorem geom_inv (a:ℂ) : geom a*(1-C a*X)=1 := by
  rw [mul_sub,mul_one,←mul_assoc]
  ext n
  cases n with
  | zero => simp [geom]
  | succ n => simp [PowerSeries.coeff_succ_mul_X,geom,pow_succ]

theorem den_roots (a b:ℤ) (α β:ℂ) (hs:α+β=(a:ℂ)) (hp:α*β=(b:ℂ)) :
    PowerSeries.map (Int.castRingHom ℂ) (den a b) =
      (1-C (α^2)*X)*(1-C (α*β)*X)*(1-C (β^2)*X) := by
  unfold den
  simp only [map_sub,map_add,map_mul,map_one,map_pow,PowerSeries.map_C,PowerSeries.map_X,Int.coe_castRingHom]
  rw [←hs,←hp]
  simp only [map_sub,map_add,map_mul,map_pow]
  ring

theorem sym_geom (a b:ℤ) (α β:ℂ) (hs:α+β=(a:ℂ)) (hp:α*β=(b:ℂ)) :
    PowerSeries.map (Int.castRingHom ℂ) (symSeries a b) =
      geom (α^2)*geom (α*β)*geom (β^2) := by
  let F := PowerSeries.map (Int.castRingHom ℂ) (symSeries a b)
  let P := PowerSeries.map (Int.castRingHom ℂ) (den a b)
  let G := geom (α^2)*geom (α*β)*geom (β^2)
  have hF : P*F=1 := by
    unfold P F
    rw [←map_mul,symSeries_inverse,map_one]
  have hG : G*P=1 := by
    unfold G P
    rw [den_roots a b α β hs hp]
    calc
      _ = (geom (α^2)*(1-C (α^2)*X))*
          (geom (α*β)*(1-C (α*β)*X))*
          (geom (β^2)*(1-C (β^2)*X)) := by ring
      _ = _ := by simp only [geom_inv,mul_one]
  change F=G
  calc
    _ = (G*P)*F := by rw [hG,one_mul]
    _ = G := by rw [mul_assoc,hF,mul_one]

theorem two_factor (A B:PowerSeries ℂ) (r:ℝ) (hr:0≤r)
    (hA:∀ n,‖A.coeff n‖≤r^n) (hB:∀ n,‖B.coeff n‖≤r^n) (n:ℕ) :
    ‖(A*B).coeff n‖≤(n+1:ℝ)*r^n := by
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ‖A.coeff ij.1*B.coeff ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal n,r^n := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [norm_mul,←Finset.HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := by simp

theorem three_factor (A B C':PowerSeries ℂ) (r:ℝ) (hr:0≤r)
    (hA:∀ n,‖A.coeff n‖≤r^n) (hB:∀ n,‖B.coeff n‖≤r^n)
    (hC:∀ n,‖C'.coeff n‖≤r^n) (n:ℕ) :
    ‖(A*B*C').coeff n‖≤(n+1:ℝ)^2*r^n := by
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ‖(A*B).coeff ij.1*C'.coeff ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal n,(n+1:ℝ)*r^n := by
      apply Finset.sum_le_sum
      intro ij hij
      have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hi : (ij.1:ℝ)≤n := by exact_mod_cast (show ij.1≤n by omega)
      rw [norm_mul]
      calc
        _ ≤ ((ij.1+1:ℝ)*r^ij.1)*r^ij.2 :=
          mul_le_mul (two_factor A B r hr hA hB _) (hC _) (norm_nonneg _) (by positivity)
        _ = (ij.1+1:ℝ)*r^n := by rw [mul_assoc,←pow_add,hh]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr _)
    _ = _ := by simp; ring

theorem sym_local_bound (E:WeierstrassCurve ℚ) (p k:ℕ) (hp:p.Prime) :
    |((symSeries (E.LFunction p) (quadratic E p hp)).coeff k:ℝ)| ≤
      (k+1:ℝ)^2*(p:ℝ)^k := by
  obtain ⟨α,β,hs,hb,ha,hb'⟩ := elliptic_roots E p hp
  have hr : (0:ℝ)≤p := by positivity
  have hsqrt : (Real.sqrt p)^2=p := Real.sq_sqrt hr
  have ha2 : ‖α^2‖≤p := by rw [norm_pow,←hsqrt]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 : ‖β^2‖≤p := by rw [norm_pow,←hsqrt]; exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
  have hab : ‖α*β‖≤p := by rw [norm_mul,←hsqrt,pow_two]; gcongr
  have hn : |((symSeries (E.LFunction p) (quadratic E p hp)).coeff k:ℝ)| =
      ‖(PowerSeries.map (Int.castRingHom ℂ) (symSeries (E.LFunction p) (quadratic E p hp))).coeff k‖ := by
    simp [Complex.norm_intCast]
  rw [hn,sym_geom _ _ α β hs hb]
  apply three_factor _ _ _ _ hr
  · intro j; simpa [geom] using pow_le_pow_left₀ (norm_nonneg _) ha2 j
  · intro j; simpa [geom] using pow_le_pow_left₀ (norm_nonneg _) hab j
  · intro j; simpa [geom] using pow_le_pow_left₀ (norm_nonneg _) hb2 j

#print axioms den_roots
#print axioms sym_geom
#print axioms three_factor
#print axioms sym_local_bound
end FearlessSymAnalytic
