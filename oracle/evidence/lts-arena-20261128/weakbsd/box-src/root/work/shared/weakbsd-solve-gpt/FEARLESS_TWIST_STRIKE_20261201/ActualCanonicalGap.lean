import RationalHeightBox
/-! Genuine all-rational-curve canonical height package with explicit
height-box torsion threshold. The comparison constant D is existential
until a concrete bound is supplied; no GZK premise is hidden. -/
namespace FearlessHeight
open Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 10000000

theorem canonical_exists (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ g:E.Point→ℝ,(∀ x,0≤g x) ∧
      (∀ x y,g (x+y)+g (x-y)=2*(g x+g y)) ∧
      ∃ D:ℝ,0≤D ∧ ∀ x,|g x-x.mwHeight|≤D := by
  obtain ⟨C,hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  exact exists_canonical (fun P:E.Point=>P.mwHeight)
    (fun P=>by rw [Point.mwHeight_eq_logHeight]; exact logHeight_nonneg _)
    hC

noncomputable def canonicalHeight (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    E.Point→ℝ := (canonical_exists E).choose

theorem canonical_properties (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (∀ x,0≤canonicalHeight E x) ∧
    (∀ x y,canonicalHeight E (x+y)+canonicalHeight E (x-y)=
       2*(canonicalHeight E x+canonicalHeight E y)) ∧
    ∃ D:ℝ,0≤D ∧ ∀ x,|canonicalHeight E x-x.mwHeight|≤D :=
  (canonical_exists E).choose_spec

theorem canonical_height_nsmul (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (P:E.Point) (n:ℕ) :
    canonicalHeight E (n • P)=(n:ℝ)^2*canonicalHeight E P :=
  canonical_nsmul (canonical_properties E).2.1 P n

theorem naive_finite (E:WeierstrassCurve.Affine ℚ) (B:ℝ) :
    {P:E.Point | P.mwHeight≤B}.Finite := by
  simpa only [Point.mwHeight_eq_logHeight] using
    (finite_logHeight_le (W:=E) inferInstance B)

theorem canonical_actual_gap (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ δ:ℝ,0<δ ∧ ∀ P:E.Point,
      canonicalHeight E P≤δ ↔ IsOfFinAddOrder P := by
  obtain ⟨D,_,hD⟩ := (canonical_properties E).2.2
  exact height_gap _ (fun P:E.Point=>P.mwHeight) (canonical_properties E).2.1
    D hD (naive_finite E)

theorem canonical_height_zero_iff (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (P:E.Point) : canonicalHeight E P=0 ↔ IsOfFinAddOrder P := by
  obtain ⟨δ,hδ,h⟩ := canonical_actual_gap E
  constructor
  · intro hz
    exact (h P).mp (by linarith)
  · exact canonical_zero_of_torsion _ (canonical_properties E).2.1 P

noncomputable def N (M:ℕ) : ℕ := 3*((2*M+1)*(M+1))

noncomputable def threshold (M:ℕ) : ℝ := 1/((N M+1:ℕ):ℝ)^2

theorem threshold_pos (M:ℕ) : 0<threshold M := by unfold threshold; positivity

theorem explicit_torsion_gate (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (D:ℝ) (hD:∀ P:E.Point,|canonicalHeight E P-P.mwHeight|≤D)
    (M:ℕ) (hM:Real.exp (1+D)≤M) (P:E.Point)
    (hsmall:canonicalHeight E P≤threshold M) : IsOfFinAddOrder P := by
  obtain ⟨S,hS,hcover⟩ := explicit_naive_height_cover E (1+D) M hM
  apply finite_box_torsion (canonicalHeight E) (canonical_height_nsmul E) 1 zero_lt_one
    (N M) S _ hS P hsmall
  intro Q hQ
  apply hcover
  have hh := (abs_le.mp (hD Q)).1
  linarith

theorem finite_multiple_torsion_gate (E:WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (D:ℝ) (hD:∀ P:E.Point,|canonicalHeight E P-P.mwHeight|≤D)
    (M:ℕ) (hM:Real.exp (1+D)≤M) (P:E.Point) (k:ℕ)
    (hk:((2^k • P).mwHeight+D) ≤ (4:ℝ)^k*threshold M) : IsOfFinAddOrder P := by
  apply explicit_torsion_gate E D hD M hM P
  have h := (abs_le.mp (hD (2^k • P))).2
  rw [canonical_height_nsmul E P] at h
  push_cast at h
  rw [←pow_mul, Nat.mul_comm k 2,pow_mul] at h
  norm_num at h
  have hp : (0:ℝ)<4^k := by positivity
  by_contra hn
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp
  linarith only [h,hk,hh]

#print axioms canonical_exists
#print axioms canonical_properties
#print axioms canonical_actual_gap
#print axioms canonical_height_zero_iff
#print axioms explicit_torsion_gate
#print axioms finite_multiple_torsion_gate
end FearlessHeight
