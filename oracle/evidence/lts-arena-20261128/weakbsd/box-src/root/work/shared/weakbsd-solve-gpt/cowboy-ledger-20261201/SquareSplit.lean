import SymEuler
import ZetaHalf
/-! Honest analytic split of the square layer, on its actual half-plane of absolute convergence. -/
namespace CowboySymSquare
open Campaign3Inverse FearlessGlobalRecurrence Complex Filter
open scoped Topology

theorem symTrace_bound (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ‖(symTrace E p hp:ℂ)‖ ≤ 3*(p:ℝ) := by
  obtain ⟨α,β,ha,hb,h,hα,hβ⟩ := symTrace_roots E p hp
  rw [h]
  have hs : (Real.sqrt p)^2 = (p:ℝ) := Real.sq_sqrt (by positivity)
  have ha2 : ‖α^2‖ ≤ p := by
    rw [norm_pow,← hs]; exact pow_le_pow_left₀ (norm_nonneg _) hα _
  have hb2 : ‖β^2‖ ≤ p := by
    rw [norm_pow,← hs]; exact pow_le_pow_left₀ (norm_nonneg _) hβ _
  have hab : ‖α*β‖ ≤ p := by rw [norm_mul,← hs,pow_two]; gcongr
  calc
    _ ≤ ‖α^2‖+‖α*β‖+‖β^2‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

noncomputable def squareTerm (a : Nat.Primes → ℂ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  LSeries.term (fun _ => log (p.val:ℂ)*a p) s (p.val^2)

theorem squareTerm_summable (a : Nat.Primes → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ C*(p.val:ℝ)) (s : ℂ) (hs : 1 < s.re) :
    Summable (squareTerm a s) := by
  let δ := s.re - 1
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hsum : Summable (fun p : Nat.Primes => (C/δ)*(p.val:ℝ)^(-s.re)) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left (C/δ)).comp_injective
      Subtype.val_injective
  refine Summable.of_norm_bounded hsum ?_
  intro p
  have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hp2 : 0 < p.val^2 := pow_pos p.prop.pos _
  have hlog := Real.log_nonneg (show 1 ≤ (p.val:ℝ) by exact_mod_cast p.prop.one_lt.le)
  unfold squareTerm
  rw [LSeries.norm_term_eq,if_neg hp2.ne',norm_mul,norm_log_nat p.val p.prop,Nat.cast_pow,
    ← Real.rpow_natCast (p.val:ℝ) 2, ← Real.rpow_mul hp0.le]
  calc
    _ ≤ (Real.log p.val*(C*(p.val:ℝ)))/(p.val:ℝ)^(2*s.re) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha p) hlog) (by positivity)
    _ ≤ (((p.val:ℝ)^δ/δ)*(C*(p.val:ℝ)))/(p.val:ℝ)^(2*s.re) := by
      gcongr
      exact Real.log_le_rpow_div hp0.le hd
    _ = _ := by
      rw [div_eq_mul_inv,div_eq_mul_inv,← Real.rpow_neg hp0.le]
      have h : (p.val:ℝ)^δ * δ⁻¹ * (C*(p.val:ℝ)) * (p.val:ℝ)^(-(2*s.re)) =
          (C/δ) * ((p.val:ℝ)^δ * (p.val:ℝ) * (p.val:ℝ)^(-(2*s.re))) := by ring
      have hmul : (p.val:ℝ)^δ * (p.val:ℝ) = (p.val:ℝ)^(δ+1) := by
        rw [Real.rpow_add hp0,Real.rpow_one]
      rw [h,hmul,← Real.rpow_add hp0]
      congr 2
      dsimp [δ]; ring

noncomputable def SymPrimePart (E : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, squareTerm (fun q => (symTrace E q.val q.prop:ℂ)) s p
noncomputable def TatePrimePart (E : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, squareTerm (fun q => (quadratic E q.val q.prop:ℂ)) s p

theorem square_part_split (E : WeierstrassCurve ℚ) (s : ℂ) (hs : 1 < s.re) :
    SquarePart E s = SymPrimePart E s - TatePrimePart E s := by
  unfold SquarePart SymPrimePart TatePrimePart
  have hS := squareTerm_summable (fun q => (symTrace E q.val q.prop:ℂ)) 3 (by norm_num)
    (fun q => symTrace_bound E q.val q.prop) s hs
  have hT := squareTerm_summable (fun q => (quadratic E q.val q.prop:ℂ)) 1 (by norm_num)
    (fun q => by simpa using quadratic_bound E q.val q.prop) s hs
  rw [← hS.tsum_sub hT]
  apply tsum_congr
  intro p
  unfold squareTerm
  simp only [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero)]
  rw [mangoldt_square_split E p.val p.prop]
  ring

#print axioms symTrace_bound
#print axioms squareTerm_summable
#print axioms square_part_split
end CowboySymSquare
