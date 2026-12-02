import FearlessTailNumeric
namespace FearlessGridClose
open FearlessExplicit2605 FearlessExplicitClose FearlessSeriesBracket FearlessTail3 FearlessTailNumeric FearlessMomentGrid
open MeasureTheory Set Real Finset
set_option maxHeartbeats 10000000

noncomputable def a (k:ℕ) : ℝ := ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ)

theorem positive_third_of_grid (K:ℕ) (x p n l u:ℕ→ℝ)
    (hx : Monotone x) (h0 : x 0=1) (hT:200000≤x K)
    (hp:∀ i<K,p i≤pos a C 100000 (x (i+1)))
    (hn:∀ i<K,neg a C 100000 (x i)≤n i)
    (hl:∀ i<K,0≤l i ∧ l i≤Real.log (x i)^3)
    (hu:∀ i<K,Real.log (x (i+1))^3≤u i)
    (hs : 1 < ∑ i∈range K,(x (i+1)-x i)*
      (if 0 ≤ p i-n i-1/10000 then (p i-n i-1/10000)*l i else (p i-n i-1/10000)*u i)) :
    0<H 3 := by
  let d (i:ℕ) := (x (i+1)-x i)*
      (if 0 ≤ p i-n i-1/10000 then (p i-n i-1/10000)*l i else (p i-n i-1/10000)*u i)
  have hi := (moment_integrable 3).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  have hcell (i:ℕ) (hik:i<K) : d i ≤ ∫ t in Ioc (x i) (x (i+1)), Real.log t^3*F t := by
    have hxi : 1≤x i := h0 ▸ hx (Nat.zero_le i)
    have hxx : x i≤x (i+1) := hx (Nat.le_succ i)
    apply cell_lower F (x i) (x (i+1)) (p i-n i-1/10000) (l i) (u i)
      hxi hxx (hl i hik).1 (hl i hik).2 (hu i hik)
    · intro t ht
      have h := (bracket a coefficient_bound C Cpos 100000 (x i) t (x (i+1))
        (by linarith) ht.1.le ht.2 (1/10000)
        (uniform_fourier_tail t (hxi.trans ht.1.le))).1
      rw [series_eq]
      change _ ≤ series a C t
      linarith [hp i hik,hn i hik]
    · exact hi.mono_set (fun _ ht => hxi.trans_lt ht.1)
  have htail := (abs_le.mp (remote_integral_tail (x K) hT)).1
  have hh := full_lower (fun t => Real.log t^3*F t) x d K 1 hx h0 hi hcell htail
  unfold H
  change 1 < ∑ i∈range K,d i at hs
  linarith

theorem E2605_of_grid_and_rank_one (K:ℕ) (x p n l u:ℕ→ℝ)
    (hx : Monotone x) (h0 : x 0=1) (hT:200000≤x K)
    (hp:∀ i<K,p i≤pos a C 100000 (x (i+1)))
    (hn:∀ i<K,neg a C 100000 (x i)≤n i)
    (hl:∀ i<K,0≤l i ∧ l i≤Real.log (x i)^3)
    (hu:∀ i<K,Real.log (x (i+1))^3≤u i)
    (hs : 1 < ∑ i∈range K,(x (i+1)-x i)*
      (if 0 ≤ p i-n i-1/10000 then (p i-n i-1/10000)*l i else (p i-n i-1/10000)*u i))
    (hgzk : meromorphicOrderAt L 1=(1:ℕ) →
      Module.finrank ℤ (FearlessSquarefreeAnalytic.W 2605).toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine :=
  rank3_from_rank_one_theorem hgzk
    (ne_of_gt (positive_third_of_grid K x p n l u hx h0 hT hp hn hl hu hs))

#print axioms positive_third_of_grid
#print axioms E2605_of_grid_and_rank_one
end FearlessGridClose
