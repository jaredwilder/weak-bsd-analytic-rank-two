import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyComparison
import OAI.NumberTheory.Transcendence.MixedTate.Twists.Adapted
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-! LC32 (step 20): THE LIBRARY'S RATIONAL COMPARISON, called for a curve over ℚ and its newform.
For every modular symbol s of the newform and the curve's own period vector v (an adapted frame: the rational
holomorphic differential against a rational Betti frame), s + conj s is a RATIONAL multiple of v_j + conj v_j.
Everything deep is the library's: Twists.ratio (Plane.lean), Symbols.symbol_span, packetMatches, matches_coeff. -/

open Matrix
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Twists
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MumfordTate.CForms OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

namespace FullBSDQ.LCLib

instance instMixed : OAI.NumberTheory.Transcendence.Geo.Mixed :=
  OAI.NumberTheory.Transcendence.Geo.Mixed.assembled
instance instConjJump : OAI.NumberTheory.Transcendence.MumfordTate.ConjJump :=
  OAI.NumberTheory.Transcendence.MumfordTate.ConjJump.assembled
instance instFrameMixed : OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed :=
  OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assembled
instance instFrobDensity : OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity :=
  OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assembled
instance instECTrace : OAI.NumberTheory.Transcendence.MixedTate.Twists.ECTrace :=
  OAI.NumberTheory.Transcendence.MixedTate.Twists.ECTrace.assembled
instance instAbsComp : OAI.NumberTheory.Transcendence.Deep.AbsoluteComparison :=
  OAI.NumberTheory.Transcendence.Deep.AbsoluteComparison.assembled
instance instWeightTheory : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory :=
  OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assembled
instance instExpTheory : OAI.NumberTheory.Transcendence.AGp.ExpTheory :=
  OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled

/-- **Rational comparison of plus-periods (library).** For a curve `E` over ℚ, an adapted period frame `U` of `E`,
the newform `g` with the same L-series coefficients, and any `γ ∈ SL₂(ℤ)`: there is an index `j` with
`v_j + conj v_j ≠ 0` and a RATIONAL `R` with `symbol γ g + conj (symbol γ g) = R · (v_j + conj v_j)`. -/
theorem symbol_plus_rat (E : OAI.NumberTheory.Transcendence.Modularity.EC ℚ) (U : Adapted E)
    (g : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (hg : Associated E g)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ j : Fin 2, U.v j + conj (U.v j) ≠ 0 ∧ ∃ R : ℚ,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ g +
        conj (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ g) = (R : ℂ) * (U.v j + conj (U.v j)) := by
  have eu := OAI.NumberTheory.Transcendence.Modularity.EC.EulerGoodTheory.assembled
  obtain ⟨ksd, ⟨_, input⟩, hz⟩ :=
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.KSInputs.assembled Deep.comparisonPP inferInstance
  let f : Newform 0 := two.symm g
  have e : f.a = coeff E := hg.2
  have hr : ∀ k, ∃ r : ℚ, f.a k = r := fun k => by
    rw [e, Twists.coeff]
    exact ⟨E.LFunction k, by push_cast; rfl⟩
  obtain ⟨M, hM, hf⟩ := ksd.level f
  obtain ⟨T⟩ := ksd.model hM
  obtain ⟨S⟩ := ksd.space T 0
  obtain ⟨ι, ⟨r⟩⟩ := ksd.frames S
  obtain ⟨A, hA⟩ := hz S r
  have hw := packetMatches f hf hr A hA.full hA.etale
  have hvE : Matches (U.r.sys Deep.comparisonPP ⊥) U.v f.a := by
    rw [e]
    exact U.matches_coeff eu _
  have hgeo := (sysRule Deep.comparisonPP ⊥).geometric_rat U.r
  obtain ⟨j, hj⟩ := hvE.hol.exists_sign 1
  have hj' : U.v j + conj (U.v j) ≠ 0 := by simpa using hj
  refine ⟨j, hj', ?_⟩
  have hsp := Symbols.symbol_span S r (two f) (A.hol f) hf hr (hA.matches_class f hf) γ
  have hfg : two f = g := two.apply_symm_apply g
  rw [hfg] at hsp
  have key : ∀ x ∈ Submodule.span ℚ (Set.range (A.hol f)),
      ∃ R : ℚ, x + conj x = (R : ℂ) * (U.v j + conj (U.v j)) := by
    intro x hxs
    induction hxs using Submodule.span_induction with
    | mem x hxm =>
      obtain ⟨i, rfl⟩ := hxm
      obtain ⟨q, hq⟩ := hw.ratio hvE input hA.geo_mem hgeo 1 (Or.inl rfl) i j
      have hq' : (q : ℂ) = (A.hol f i + conj (A.hol f i)) / (U.v j + conj (U.v j)) := by simpa using hq
      exact ⟨q, by rw [hq', div_mul_cancel₀ _ hj']⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add]; push_cast; linear_combination ha + hb⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [Rat.smul_def, map_mul, map_ratCast]; push_cast; linear_combination (c : ℂ) * ha⟩
  exact key _ hsp

/-- If z + conj z = R·w and a = r·w with R, r rational and a a nonzero real, then Re z is a rational multiple
of a. -/
theorem re_rat_of_two_multiples (z : ℂ) (a : ℝ) (ha : a ≠ 0) (w : ℂ) (R r : ℚ)
    (hR : z + conj z = (R : ℂ) * w) (hr : (a : ℂ) = (r : ℂ) * w) : ∃ q : ℚ, z.re = (q : ℝ) * a := by
  have hr0 : (r : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr
    exact ha (by exact_mod_cast hr)
  have hw : w = (a : ℂ) / (r : ℂ) := by rw [hr, mul_div_cancel_left₀ _ hr0]
  have h1 : ((2 * z.re : ℝ) : ℂ) = (R : ℂ) * ((a : ℂ) / (r : ℂ)) := by rw [← Complex.add_conj, hR, hw]
  have h2 : ((2 * z.re : ℝ) : ℂ) = ((((R / r : ℚ) : ℝ) * a : ℝ) : ℂ) := by
    rw [h1]; push_cast; ring
  have h3 : 2 * z.re = ((R / r : ℚ) : ℝ) * a := by exact_mod_cast h2
  refine ⟨R / r / 2, ?_⟩
  push_cast at h3 ⊢
  linarith

/-- CALIBRATION FROM THE LATTICE. If a nonzero rational multiple of w lies in a conjugation-stable lattice whose
real points are ℤ·a, and w + conj w ≠ 0, then a is a rational multiple of w + conj w. -/
theorem cal_of_lattice (L : PeriodPair) (hL : ∀ z : ℂ, conj z ∈ L.lattice ↔ z ∈ L.lattice) (a : ℝ)
    (hcyc : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a) (w : ℂ) (d : ℚ) (hd : d ≠ 0)
    (hmem : (d : ℂ) * w ∈ L.lattice) (hne : w + conj w ≠ 0) :
    ∃ r : ℚ, (a : ℂ) = (r : ℂ) * (w + conj w) := by
  have h1 : conj ((d : ℂ) * w) ∈ L.lattice := (hL _).mpr hmem
  have h2 := L.lattice.add_mem hmem h1
  have e : (d : ℂ) * w + conj ((d : ℂ) * w) = ((2 * ((d : ℂ) * w).re : ℝ) : ℂ) := Complex.add_conj _
  have e2 : (d : ℂ) * w + conj ((d : ℂ) * w) = (d : ℂ) * (w + conj w) := by
    rw [map_mul, map_ratCast]; ring
  rw [e] at h2
  obtain ⟨n, hn⟩ := (hcyc _).mp h2
  have hp : (d : ℂ) * (w + conj w) = (n : ℂ) * (a : ℂ) := by
    rw [← e2, e, hn]; push_cast; ring
  have hn0 : (n : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp
    exact (mul_ne_zero (Rat.cast_ne_zero.mpr hd) hne) hp
  refine ⟨d / n, ?_⟩
  push_cast
  rw [div_mul_eq_mul_div, hp, mul_div_cancel_left₀ _ hn0]

#print axioms symbol_plus_rat
#print axioms re_rat_of_two_multiples
#print axioms cal_of_lattice

end FullBSDQ.LCLib

/-! LC27 (step 21): THE CALIBRATION. The library's elliptic cohomology calibration (IteratedPeriods,
`ellipticCohomologyCalibration`) hands, for a short Weierstrass model and ANY lattice with its g₂, g₃, a frame of H¹
whose first de Rham vector spans the Hodge line and whose period column is the lattice basis (ω₁, ω₂). A curve over ℚ
is carried to its short model by a RATIONAL change of variables; the Hodge line over ℚ has rank one, so the pulled-back
differential is a rational multiple, and the Betti pull-back matrix is rational. Hence every adapted frame of the
curve has its period values in the rational span of the curve's own lattice. -/

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Module Matrix
open Cell Groups MumfordTate MumfordTate.CForms Geo Modularity
open scoped ComplexConjugate

/-- The cell map of a rational isomorphism of curves. -/
noncomputable abbrev LCmor {E E' : EC ℚ} (f : E'.Iso E) : single E'.agp.alg ⟶ single E.agp.alg :=
  singleMap f.agp.hom.alg

/-- Over ℚ the Hodge line has rank one, so the pulled-back holomorphic class is a nonzero RATIONAL multiple. -/
theorem LC_iso_scalar {E E' : EC ℚ} (f : E'.Iso E) (U : Adapted E) (V : Adapted E') :
    ∃ c : ℚ, c ≠ 0 ∧ pullD 1 (LCmor f) (U.r.d 0) = c • V.r.d 0 := by
  let x : (single E'.agp.alg).FD 1 1 := ⟨_, V.hod⟩
  let y : (single E'.agp.alg).FD 1 1 := ⟨_, pullD_mem_FD (LCmor f) U.hod⟩
  have : y ∈ Submodule.span ℚ {x} := by
    have hx : x ≠ 0 := fun e => V.r.d.ne_zero 0 (congrArg Subtype.val e)
    rw [(finrank_eq_one_iff_of_nonzero x hx).mp (Adapted.finrank_FD E' (algebraMap ℚ ℂ))]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  refine ⟨c, ?_, congrArg Subtype.val hc.symm⟩
  intro h
  rw [h, zero_smul] at hc
  exact U.r.d.ne_zero 0 ((pullD_bijective_of_isIso 1 (LCmor f)).1
    ((congrArg Subtype.val hc.symm).trans (map_zero _).symm))

theorem LC_mulVec_v {E : EC ℚ} (U : Adapted E) : U.r.period.val *ᵥ U.v = Pi.single 0 1 := by
  rw [Adapted.v, ← mulVec_single_one, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- The period column transforms by the rational Betti pull-back matrix. -/
theorem LC_period_scalar {E E' : EC ℚ} (U : Adapted E) (V : Adapted E')
    (g : single E'.agp.alg ⟶ single E.agp.alg) (c : ℚ)
    (h : pullD 1 g (U.r.d 0) = c • V.r.d 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.map (algebraMap ℚ ℂ) *ᵥ U.v = algebraMap ℚ ℂ c • V.v := by
  suffices pullMat (algebraMap ℚ ℂ) g U.r.b V.r.b *ᵥ U.v = algebraMap ℚ ℂ c • V.v from ⟨_, this⟩
  apply minj_gl V.r.period
  rw [mulVec_mulVec, ← Frames.period_pull, ← mulVec_mulVec, mulVec_smul,
    LC_mulVec_v, LC_mulVec_v, mulVec_single_one]
  funext i
  simp [LinearMap.toMatrixOver, LinearMap.toMatrix_apply, h, Finsupp.single_apply,
    Pi.single_apply, eq_comm]
  split <;> first | rfl | simp

/-- The library's calibrated frame of a short model: its period column is the lattice basis. -/
theorem LC_short_adapted
    (s : IteratedPeriods.EllipticCohomologyFrame.ShortWeierstrassModel ℚ) (L : PeriodPair)
    (h : IteratedPeriods.EllipticCohomologyFrame.MatchesLattice s (algebraMap ℚ ℂ) L) :
    ∃ U : Adapted s.ellipticCurve, U.v 0 = L.ω₁ ∧ U.v 1 = L.ω₂ := by
  obtain ⟨η, hη, -⟩ := @Elliptic.QuasiTheory.quasis Elliptic.QuasiTheory.assembled L
  obtain ⟨r, -, -, hF, hP⟩ :=
    IteratedPeriods.EllipticCohomologyFrame.ellipticCohomologyCalibration s (algebraMap ℚ ℂ) L h η hη
  refine ⟨⟨r, by rw [hF]; exact Submodule.mem_span_singleton_self _⟩, ?_, ?_⟩
  · show (r.period⁻¹).val.col 0 0 = L.ω₁
    rw [hP]
    simp [Elliptic.quasiTable, Matrix.col, Matrix.transpose]
  · show (r.period⁻¹).val.col 0 1 = L.ω₂
    rw [hP]
    simp [Elliptic.quasiTable, Matrix.col, Matrix.transpose]

/-- The rational change of variables that puts a curve over ℚ into short form. -/
def LC_shortChange (C : WeierstrassCurve ℚ) : WeierstrassCurve.VariableChange ℚ :=
  ⟨1, -C.b₂ / 12, -C.a₁ / 2, -C.a₃ / 2 + C.a₁ * C.b₂ / 24⟩

theorem LC_short_eq (C : WeierstrassCurve ℚ) :
    LC_shortChange C • C =
      (⟨0, 0, 0, -((-2 * C.b₄ + C.b₂ ^ 2 / 12) / 4),
        -(-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216) / 4⟩ : WeierstrassCurve ℚ) := by
  ext
  all_goals simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, LC_shortChange, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, inv_one, Units.val_one, one_pow, one_mul]
  all_goals ring

/-- The short model of a curve over ℚ, with the invariants of its lattice. -/
noncomputable def LC_shortModel (C : WeierstrassCurve ℚ) [C.IsElliptic] :
    IteratedPeriods.EllipticCohomologyFrame.ShortWeierstrassModel ℚ where
  a := (-2 * C.b₄ + C.b₂ ^ 2 / 12) / 4
  b := -(-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216) / 4
  ell := by rw [← LC_short_eq C]; infer_instance

/-- The curve and its short model are isomorphic over ℚ. -/
noncomputable def LC_shortIso (C : WeierstrassCurve ℚ) [C.IsElliptic] :
    (LC_shortModel C).ellipticCurve.Iso (⟨C⟩ : EC ℚ) :=
  ⟨LC_shortChange C, EC.coe_injective (LC_short_eq C)⟩

/-- **Calibration of a curve over ℚ against its lattice.** EVERY adapted period frame of the curve has both of its
period values in the rational span of the lattice with the curve's g₂, g₃. -/
theorem LC_curve_calibrated_all (C : WeierstrassCurve ℚ) [C.IsElliptic] (L : PeriodPair)
    (hg2 : L.g₂ = ((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ))
    (hg3 : L.g₃ = ((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ))
    (V : Adapted (⟨C⟩ : EC ℚ)) :
    ∀ j : Fin 2, ∃ d : ℚ, d ≠ 0 ∧ (d : ℂ) * V.v j ∈ L.lattice := by
  have hm : IteratedPeriods.EllipticCohomologyFrame.MatchesLattice (LC_shortModel C) (algebraMap ℚ ℂ) L := by
    constructor
    · show L.g₂ = 4 * algebraMap ℚ ℂ ((-2 * C.b₄ + C.b₂ ^ 2 / 12) / 4)
      rw [hg2, eq_ratCast]
      push_cast
      ring
    · show L.g₃ = -4 * algebraMap ℚ ℂ (-(-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216) / 4)
      rw [hg3, eq_ratCast]
      push_cast
      ring
  obtain ⟨U, h0, h1⟩ := LC_short_adapted (LC_shortModel C) L hm
  obtain ⟨c, hc, hpull⟩ := LC_iso_scalar (LC_shortIso C).symm U V
  obtain ⟨M, hM⟩ := LC_period_scalar U V (LCmor (LC_shortIso C).symm) c hpull
  intro j
  have hj : ((M j 0 : ℚ) : ℂ) * L.ω₁ + ((M j 1 : ℚ) : ℂ) * L.ω₂ = (c : ℂ) * V.v j := by
    have := congrFun hM j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1] using this
  have e0 : ((M j 0 : ℚ) : ℂ) * (((M j 0).den : ℕ) : ℂ) = (((M j 0).num : ℤ) : ℂ) := by
    exact_mod_cast Rat.mul_den_eq_num (M j 0)
  have e1 : ((M j 1 : ℚ) : ℂ) * (((M j 1).den : ℕ) : ℂ) = (((M j 1).num : ℤ) : ℂ) := by
    exact_mod_cast Rat.mul_den_eq_num (M j 1)
  refine ⟨c * (M j 0).den * (M j 1).den,
    mul_ne_zero (mul_ne_zero hc (Nat.cast_ne_zero.mpr (M j 0).den_ne_zero))
      (Nat.cast_ne_zero.mpr (M j 1).den_ne_zero), ?_⟩
  have key : ((c * (M j 0).den * (M j 1).den : ℚ) : ℂ) * V.v j =
      (((M j 0).num * (M j 1).den : ℤ) : ℂ) * L.ω₁ + (((M j 1).num * (M j 0).den : ℤ) : ℂ) * L.ω₂ := by
    push_cast
    linear_combination (-(((M j 0).den : ℕ) : ℂ) * (((M j 1).den : ℕ) : ℂ)) * hj +
      (((M j 1).den : ℕ) : ℂ) * L.ω₁ * e0 + (((M j 0).den : ℕ) : ℂ) * L.ω₂ * e1
  rw [key]
  refine add_mem ?_ ?_
  · have := L.lattice.smul_mem ((M j 0).num * (M j 1).den : ℤ) L.ω₁_mem_lattice
    rwa [zsmul_eq_mul] at this
  · have := L.lattice.smul_mem ((M j 1).num * (M j 0).den : ℤ) L.ω₂_mem_lattice
    rwa [zsmul_eq_mul] at this

/-- Some adapted period frame of the curve has its period values in the rational span of the curve's lattice. -/
theorem LC_curve_calibrated (C : WeierstrassCurve ℚ) [C.IsElliptic] (L : PeriodPair)
    (hg2 : L.g₂ = ((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ))
    (hg3 : L.g₃ = ((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ)) :
    ∃ U : Adapted (⟨C⟩ : EC ℚ), ∀ j : Fin 2, ∃ d : ℚ, d ≠ 0 ∧ (d : ℂ) * U.v j ∈ L.lattice := by
  obtain ⟨V⟩ := Adapted.nonempty (⟨C⟩ : EC ℚ)
  exact ⟨V, LC_curve_calibrated_all C L hg2 hg3 V⟩

end OAI.NumberTheory.Transcendence.MixedTate.Twists

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.LC_curve_calibrated_all
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.LC_short_adapted
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.LC_iso_scalar
#print axioms FullBSDQ.LCLib.symbol_plus_rat
#print axioms OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame.ellipticCohomologyCalibration
