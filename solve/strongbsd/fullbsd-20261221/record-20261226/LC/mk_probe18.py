"""Step 9 probe bodies (seven lemmas toward 'the tail integral is a half period').
usage (from solve-strongbsd-20261221): python -u LC/mk_probe18.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
HEAD = ("(C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)\n"
        "    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)\n"
        "    (σ : (%s.Short τ).Iso (@%s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))" % (EC, EC))
MH = "(M : PeriodPair) (hMs : %s.LatticeScale (%s.stdPair τ) M (%s)⁻¹)" % (EL, EL, U)

rper = """/-- LC18: a lattice that equals its own conjugate contains a nonzero REAL period. -/
theorem real_period_exists (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ L.lattice := by
  by_cases h1 : L.ω₁.re = 0
  · by_cases h2 : L.ω₂.re = 0
    · exfalso
      have hind := LinearIndependent.pair_iff.mp L.indep (L.ω₂.im) (-L.ω₁.im) (by
        apply Complex.ext <;> simp [h1, h2] <;> ring)
      have hω2 : L.ω₂ = 0 := Complex.ext h2 (by simpa using hind.1)
      have h01 := LinearIndependent.pair_iff.mp L.indep 0 1 (by simp [hω2])
      exact one_ne_zero h01.2
    · refine ⟨2 * L.ω₂.re, mul_ne_zero two_ne_zero h2, ?_⟩
      have e : ((2 * L.ω₂.re : ℝ) : ℂ) = L.ω₂ + (starRingEnd ℂ) L.ω₂ := (Complex.add_conj L.ω₂).symm
      rw [e]
      exact L.lattice.add_mem L.ω₂_mem_lattice ((hL _).mpr L.ω₂_mem_lattice)
  · refine ⟨2 * L.ω₁.re, mul_ne_zero two_ne_zero h1, ?_⟩
    have e : ((2 * L.ω₁.re : ℝ) : ℂ) = L.ω₁ + (starRingEnd ℂ) L.ω₁ := (Complex.add_conj L.ω₁).symm
    rw [e]
    exact L.lattice.add_mem L.ω₁_mem_lattice ((hL _).mpr L.ω₁_mem_lattice)
"""

cyclic = """
/-- LC18: the real periods of such a lattice are exactly the integer multiples of one positive real number,
its smallest positive real period. -/
theorem real_periods_cyclic (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a := by
  let S : AddSubgroup ℝ :=
    { carrier := {x : ℝ | (x : ℂ) ∈ L.lattice}
      add_mem' := fun {x y} hx hy => by
        show ((x + y : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_add]; exact L.lattice.add_mem hx hy
      zero_mem' := by
        show ((0 : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_zero]; exact L.lattice.zero_mem
      neg_mem' := fun {x} hx => by
        show ((-x : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_neg]; exact L.lattice.neg_mem hx }
  have hmemS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  obtain ⟨x0, hx0, hx0m⟩ := real_period_exists L hL
  rcases S.dense_or_cyclic with hd | ⟨a, ha⟩
  · exfalso
    have hcl : IsClosed (S : Set ℝ) := L.isClosed_lattice.preimage Complex.continuous_ofReal
    have huniv : (S : Set ℝ) = Set.univ := by rw [← hcl.closure_eq]; exact hd.closure_eq
    have hall : ∀ x : ℝ, (x : ℂ) ∈ L.lattice := fun x => by
      have hx : x ∈ (S : Set ℝ) := by rw [huniv]; trivial
      exact hx
    haveI : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
    have hinj : Function.Injective (fun x : ℝ => (⟨(x : ℂ), hall x⟩ : L.lattice)) := fun x y h => by
      have h' : (x : ℂ) = (y : ℂ) := congrArg Subtype.val h
      exact Complex.ofReal_injective h'
    exact not_countable hinj.countable
  · have ha0 : a ≠ 0 := by
      intro h0
      have hx : x0 ∈ S := hx0m
      rw [ha, h0] at hx
      obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp hx
      simp at hn
      exact hx0 hn.symm
    refine ⟨|a|, abs_pos.mpr ha0, fun x => ?_⟩
    rw [← hmemS x, ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨k, by rw [h, zsmul_eq_mul]⟩
      · exact ⟨-k, by rw [h, zsmul_eq_mul]; push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨n, by rw [h, zsmul_eq_mul]⟩
      · exact ⟨-n, by rw [h, zsmul_eq_mul]; push_cast; ring⟩
"""

tcont = """/-- LC18: the tail integral of an integrable function is continuous in its lower end. -/
theorem tail_continuous (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) :
    Continuous (fun y : ℝ => ∫ t in Set.Ioi y, f t) := by
  have key : (fun y : ℝ => ∫ t in Set.Ioi y, f t) =
      fun y : ℝ => (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t := by
    funext y
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (hf.integrableOn (s := Set.Ioi (0 : ℝ)))
      (hf.integrableOn (s := Set.Ioi y))
    linarith
  rw [key]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0)
"""

curvewp = """/-- LC18: the torus coordinate is the Weierstrass function of the curve's OWN lattice plus the rational shift:
u² ℘_τ(u z) = ℘_M(z) for the curve's period pair M. -/
theorem torus_eq_curve_wp %(HEAD)s
    %(MH)s (z : ℂ) :
    %(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassP (%(U)s * z) = M.weierstrassP z := by
  have hu : %(U)s ≠ 0 := Units.ne_zero _
  have hX := hMs.X (%(U)s * z)
  rw [inv_mul_cancel_left₀ hu] at hX
  rw [hX]; field_simp
""" % dict(HEAD=HEAD, MH=MH, U=U, EL=EL)

turnmc = """/-- LC18: turning points in the curve's own lattice: 2 u s is a standard lattice point iff 2 s is a period of M. -/
theorem turning_curve_lattice %(HEAD)s
    %(MH)s (s : ℂ) :
    2 * (%(U)s * s) ∈ (%(EL)s.stdPair τ).lattice ↔ 2 * s ∈ M.lattice := by
  have hu : %(U)s ≠ 0 := Units.ne_zero _
  have h := hMs.mem (2 * (%(U)s * s))
  have e : (%(U)s)⁻¹ * (2 * (%(U)s * s)) = 2 * s := by field_simp
  rw [e] at h
  exact h.symm
""" % dict(HEAD=HEAD, MH=MH, U=U, EL=EL)

offmc = """/-- LC18: poles in the curve's own lattice: u s is a standard lattice point iff s is a period of M. -/
theorem off_curve_lattice %(HEAD)s
    %(MH)s (s : ℂ) :
    %(U)s * s ∈ (%(EL)s.stdPair τ).lattice ↔ s ∈ M.lattice := by
  have hu : %(U)s ≠ 0 := Units.ne_zero _
  have h := hMs.mem (%(U)s * s)
  rw [inv_mul_cancel_left₀ hu] at h
  exact h.symm
""" % dict(HEAD=HEAD, MH=MH, U=U, EL=EL)

sign = """/-- LC18: a continuous real function with no zero on an open interval keeps its sign there. -/
theorem sign_const_on_Ioo (g : ℝ → ℝ) (a b : ℝ) (hg : ContinuousOn g (Set.Ioo a b))
    (h0 : ∀ t ∈ Set.Ioo a b, g t ≠ 0) (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hneg : g x < 0) : g y < 0 := by
  by_contra hcon
  have hy0 : 0 < g y := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (h0 y hy))
  have hsub := isPreconnected_Ioo.intermediate_value hx hy hg
  obtain ⟨t, ht, hgt⟩ := hsub ⟨hneg.le, hy0.le⟩
  exact h0 t ht hgt
"""


def write(name, bodies, axiom):
    out = "namespace FullBSDQ.LC\n\n" + "\n".join(b.strip("\n") + "\n" for b in bodies) + \
        "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.%s\n" % axiom
    io.open("LC/probe_%s.lean" % name, "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE LC/probe_%s.lean" % name)


write("rper", [rper], "real_period_exists")
write("cyclic", [rper, cyclic], "real_periods_cyclic")
write("tcont", [tcont], "tail_continuous")
write("curvewp", [curvewp], "torus_eq_curve_wp")
write("turnmc", [turnmc], "turning_curve_lattice")
write("offmc", [offmc], "off_curve_lattice")
write("sign", [sign], "sign_const_on_Ioo")
