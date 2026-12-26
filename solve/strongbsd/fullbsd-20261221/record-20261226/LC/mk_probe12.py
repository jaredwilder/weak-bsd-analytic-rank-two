"""Build LC/probe_along.lean = probe_tail2.lean's theorems + tail_along + tail_length (step 6).
usage (from solve-strongbsd-20261221): python -u LC/mk_probe12.py"""
import io

new = """
/-- LC12: the tail integral carried along a real solution of the period equation has derivative exactly 1.
If Xr is differentiable at s with derivative d < 0, d² = Ψ₂Sq(Xr s) and Ψ₂Sq(Xr s) > 0, then
t ↦ ∫ over (Xr t, ∞) of the period integrand has derivative 1 at s. -/
theorem tail_along (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr : ℝ → ℝ) (s d : ℝ) (hX : HasDerivAt Xr d s) (hpos : 0 < W.Ψ₂Sq.eval (Xr s))
    (hd : d ^ 2 = W.Ψ₂Sq.eval (Xr s)) (hneg : d < 0) :
    HasDerivAt (fun t : ℝ => ∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) 1 s := by
  have h := (integrand_tail_deriv W hint (Xr s) hpos).comp s hX
  have hval : -(W.realPeriodIntegrand (Xr s)) * d = 1 := by
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [← hd, Real.sqrt_sq_eq_abs, abs_of_neg hneg, inv_neg, neg_neg, inv_mul_cancel₀ hneg.ne]
  exact h.congr_deriv hval

/-- LC12: the period integral between two points of a real decreasing solution of the period equation equals the
distance between their parameters: on an open interval where Xr' < 0, Xr'² = Ψ₂Sq(Xr) and Ψ₂Sq(Xr) > 0,
(∫ over (Xr y, ∞)) - (∫ over (Xr x, ∞)) = y - x. -/
theorem tail_length (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr d : ℝ → ℝ) (a b : ℝ)
    (hcond : ∀ t ∈ Set.Ioo a b, HasDerivAt Xr (d t) t ∧ 0 < W.Ψ₂Sq.eval (Xr t) ∧
      (d t) ^ 2 = W.Ψ₂Sq.eval (Xr t) ∧ d t < 0)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) =
      y - x := by
  have hG : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) 0 t := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hcond t ht
    have h0 : HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) (1 - 1) t :=
      (tail_along W hint Xr t (d t) h1 h2 h3 h4).sub (hasDerivAt_id' t)
    simpa using h0
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hG t ht).deriv) hx hy
  have hconst' : (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) - x =
      (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - y := hconst
  linarith
"""
t = io.open("LC/probe_tail2.lean", encoding="utf-8").read()
i = t.index("end FullBSDQ.LC")
out = t[:i] + new.lstrip("\n") + "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.tail_along\n#print axioms FullBSDQ.LC.tail_length\n"
io.open("LC/probe_along.lean", "w", encoding="utf-8", newline="\n").write(out)
print("WROTE LC/probe_along.lean")
