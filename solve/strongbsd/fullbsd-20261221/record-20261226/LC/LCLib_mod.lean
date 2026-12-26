module
public import Mathlib
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndMotives
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
public import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
public import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Proof
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols

noncomputable section

section LCLibImport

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

end LCLibImport
