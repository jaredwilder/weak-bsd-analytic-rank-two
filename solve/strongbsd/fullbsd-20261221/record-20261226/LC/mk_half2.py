"""Writes LC/new_half2.lean: deriv_neg_before_half and tail_half_period (the tail integral from the torus value at
the half period a/2 equals a/2), against the bundle.
usage (from solve-strongbsd-20261221): python -u LC/mk_half2.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
LAT = "(%s.stdPair τ).lattice" % EL
CTX = ("(C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)\n"
       "    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)\n"
       "    (σ : (%(EC)s.Short τ).Iso (@%(EC)s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))\n"
       "    (M : PeriodPair) (hMs : %(EL)s.LatticeScale (%(EL)s.stdPair τ) M (%(U)s)⁻¹)\n"
       "    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)") % dict(EC=EC, EL=EL, U=U)


def X(v):
    return "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * (%s : ℂ)) + σ.c.r).re" % (U, EL, U, v)


def D(v):
    return "(%s ^ 3 * (%s.stdPair τ).derivWeierstrassP (%s * (%s : ℂ))).re" % (U, EL, U, v)


XF = "(fun s : ℝ => %s)" % X("s")
DF = "(fun s : ℝ => %s)" % D("s")

text = """/-- LC20: before the half period the torus coordinate is strictly decreasing: Re X'(y) < 0 for 0 < y < a/2.
(It has no zero there, so it keeps one sign; a positive sign would make X increasing, against X → +∞ at 0.) -/
theorem deriv_neg_before_half %(CTX)s
    (y : ℝ) (hy : 0 < y) (hya : y < a / 2) : %(Dy)s < 0 := by
  have hfacts : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), %(U)s * (t : ℂ) ∉ %(LAT)s ∧ %(DF)s t ≠ 0 :=
    fun t ht => no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2
  have hcont : ContinuousOn %(DF)s (Set.Ioo (0 : ℝ) (a / 2)) :=
    fun t ht => (deriv_re_continuousAt C τ hCE σ t (hfacts t ht).1).continuousWithinAt
  by_contra hcon
  have hpos_y : 0 < %(DF)s y := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hfacts y ⟨hy, hya⟩).2)
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), 0 < %(DF)s t := by
    intro t ht
    by_contra hc
    have hneg : %(DF)s t < 0 := lt_of_le_of_ne (not_lt.mp hc) (hfacts t ht).2
    have h := sign_const_on_Ioo %(DF)s 0 (a / 2) hcont (fun s hs => (hfacts s hs).2) t y ht ⟨hy, hya⟩ hneg
    linarith
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), HasDerivAt %(XF)s (%(DF)s t) t := fun t ht =>
    (real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) (hfacts t ht).1).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1
  have hmono : StrictMonoOn %(XF)s (Set.Ioo (0 : ℝ) (a / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (a / 2))
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      exact hpos t ht
  have htop := torus_tendsto_atTop C τ hCE σ
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), %(XF)s y + 1 ≤ %(XF)s t :=
    htop.eventually (Filter.eventually_ge_atTop (%(XF)s y + 1))
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) y := by
    first
      | exact Ioo_mem_nhdsGT hy
      | exact Ioo_mem_nhdsWithin_Ioi' hy
  obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
  have hlt := hmono ⟨ht2.1, by linarith [ht2.2]⟩ ⟨hy, hya⟩ ht2.2
  linarith

/-- LC20: THE TAIL IS THE HALF PERIOD. For the smallest positive real period a of the curve's lattice, the curve's
period integral over (Re X(a/2), ∞) equals a/2. -/
theorem tail_half_period %(CTX)s
    (φ : ℚ →+* ℝ) (hint : MeasureTheory.Integrable (C.map φ).realPeriodIntegrand) :
    (∫ v in Set.Ioi (%(XF)s (a / 2)), (C.map φ).realPeriodIntegrand v) = a / 2 := by
  have hoff : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), %(U)s * (t : ℂ) ∉ %(LAT)s :=
    fun t ht => (no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2).1
  have hneg : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), %(DF)s t < 0 :=
    fun t ht => deriv_neg_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2
  have hlen := branch_length C τ hCE σ φ hint 0 (a / 2) hoff hneg
  have hA : ∀ y ∈ Set.Ioo (0 : ℝ) (a / 2),
      (∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v) = y := by
    intro y hy
    have h0 : Filter.Tendsto (fun x : ℝ => ∫ v in Set.Ioi (%(XF)s x), (C.map φ).realPeriodIntegrand v)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
      (tail_tendsto_zero (C.map φ).realPeriodIntegrand 0 hint.integrableOn).comp
        (torus_tendsto_atTop C τ hCE σ)
    have h1 : Filter.Tendsto
        (fun x : ℝ => (∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v) - (y - x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v) - (y - 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.sub (Filter.tendsto_id.mono_left nhdsWithin_le_nhds))
    have heq : (fun x : ℝ => ∫ v in Set.Ioi (%(XF)s x), (C.map φ).realPeriodIntegrand v)
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun x : ℝ => (∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v) - (y - x)) := by
      have hmem : Set.Ioo (0 : ℝ) y ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        first
          | exact Ioo_mem_nhdsGT hy.1
          | exact Ioo_mem_nhdsWithin_Ioi' hy.1
      filter_upwards [hmem] with x hx
      have h2 := hlen x y ⟨hx.1, by linarith [hx.2, hy.2]⟩ hy
      linarith
    have h3 := tendsto_nhds_unique (h0.congr' heq) h1
    linarith
  have hoffa : %(U)s * ((a / 2 : ℝ) : ℂ) ∉ %(LAT)s :=
    (off_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc (a / 2) (by linarith) (by linarith))
  have hcontX : ContinuousAt %(XF)s (a / 2) :=
    (real_branch _ _ (a / 2) (torus_ode C τ hCE σ ((a / 2 : ℝ) : ℂ) hoffa).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1.continuousAt
  have hcontF := tail_continuous (C.map φ).realPeriodIntegrand hint
  have hH : Filter.Tendsto (fun y : ℝ => ∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v)
      (nhdsWithin (a / 2) (Set.Iio (a / 2)))
      (nhds (∫ v in Set.Ioi (%(XF)s (a / 2)), (C.map φ).realPeriodIntegrand v)) :=
    ((hcontF.continuousAt.comp hcontX).tendsto).mono_left nhdsWithin_le_nhds
  have hid : Filter.Tendsto (fun y : ℝ => y) (nhdsWithin (a / 2) (Set.Iio (a / 2))) (nhds (a / 2)) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have heq2 : (fun y : ℝ => ∫ v in Set.Ioi (%(XF)s y), (C.map φ).realPeriodIntegrand v)
      =ᶠ[nhdsWithin (a / 2) (Set.Iio (a / 2))] (fun y : ℝ => y) := by
    have hmem : Set.Ioo (0 : ℝ) (a / 2) ∈ nhdsWithin (a / 2) (Set.Iio (a / 2)) := by
      first
        | exact Ioo_mem_nhdsLT (by linarith)
        | exact Ioo_mem_nhdsWithin_Iio' (by linarith)
    filter_upwards [hmem] with y hy using hA y hy
  exact tendsto_nhds_unique (hH.congr' heq2) hid
""" % dict(CTX=CTX, U=U, LAT=LAT, Dy=D("y"), DF=DF, XF=XF)
io.open("LC/new_half2.lean", "w", encoding="utf-8", newline="\n").write(text)
print("WROTE LC/new_half2.lean")
