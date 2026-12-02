import TriplePointFormula
import Mathlib
/-!
MAJOR ODD-PRIME DESCENT HARDWALL:
UNCONDITIONAL 3-divisibility of the ACTUAL Mathlib elliptic group
of every congruent-number model y²=x³−a²x over EVERY algebraically
closed characteristic-zero field. This removes the missing p=3
geometric Kummer division assumption in the E2605 descent harness.

This is NOT Gross-Zagier/Kolyvagin itself. It is the genuine geometric
precondition for an odd-prime H^1 Euler-system argument, proved from
an explicitly Bézout-certified ninth-degree 3-division polynomial,
actual chord-and-tangent group law, algebraic closure, and sign choice.
-/
namespace GPT6OddPrimeDivision
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

section Actual
variable {K:Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]

/-- Genuine surjectivity of [3] on the actual E_a(K) elliptic group.
No unknown module-level `axiom`, `sorry`, or GZK-height condition. -/
theorem congruent_algclosed_tripling
    (a:K) (ha:a≠0) (E:WeierstrassCurve K)
    (hE:E=⟨0,0,0,-a^2,0⟩) (P:E.toAffine.Point) :
      ∃ Q:E.toAffine.Point,(3:ℕ) • Q=P := by
  haveI : E.IsElliptic := by
    rw [hE]
    constructor
    apply isUnit_iff_ne_zero.mpr
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,ha]
  cases P with
  | zero =>
      refine ⟨0, ?_⟩
      change (3:ℕ) • (0:E.toAffine.Point) = 0
      simp
  | some x y h =>
      have hcurve : y^2=curveValue a x := by
        have he := (E.toAffine.equation_iff x y).mp h.1
        rw [hE] at he
        simpa [sub_eq_add_neg,curveValue] using he
      by_cases hy : y=0
      · have hneg : y=E.toAffine.negY x y := by
          rw [hE]
          simp [WeierstrassCurve.Affine.negY,hy]
        have htwo : Point.some x y h + Point.some x y h = 0 :=
          Point.add_self_of_Y_eq hneg
        refine ⟨Point.some x y h,?_⟩
        rw [three_nsmul,htwo]
        simp
      · obtain ⟨u,hphi,hpsi⟩ :=
          exists_ninth_degree_geometric_division_candidate a x ha
        have hxval : curveValue a x ≠0 := by
          intro hz
          have hyz : y^2=0 := by rw [hcurve,hz]
          exact (pow_ne_zero 2 hy) hyz
        have huval : curveValue a u≠0 := by
          intro hz
          have hphi2 : φ₃ a u=u*(ψ₃ a u)^2 := by
            have hh := tripling_polynomial_identity a u 0 (by
              simp [hz])
            simpa using hh
          have he : u*(ψ₃ a u)^2 = x*(ψ₃ a u)^2 :=
            hphi2.symm.trans hphi
          have heux : u=x := (mul_right_cancel₀ (pow_ne_zero 2 hpsi)) he
          exact hxval (by simpa only [heux] using hz)
        obtain ⟨v,hv2⟩ := IsAlgClosed.exists_pow_nat_eq
            (curveValue a u) (n:=2) (by decide)
        have hv : v≠0 := by
          intro hz
          apply huval
          rw [hz] at hv2
          simpa using hv2.symm
        obtain ⟨hQ,y3,h3,htriple⟩ :=
          true_three_point_from_polynomial a u v ha hv hv2 hpsi E hE
        have hx3 : φ₃ a u/(ψ₃ a u)^2=x :=
          (div_eq_iff (pow_ne_zero 2 hpsi)).mpr hphi
        have h3' : E.toAffine.Nonsingular x y3 := by
          rw [←hx3]
          exact h3
        have htrue : (3:ℕ)•Point.some u v hQ = Point.some x y3 h3' := by
          simpa only [hx3] using htriple
        have hcurve3 : y3^2=curveValue a x := by
          have he := (E.toAffine.equation_iff x y3).mp
            ((equation_iff_nonsingular).mpr h3')
          rw [hE] at he
          simpa [sub_eq_add_neg,curveValue] using he
        have hsq : y3^2=y^2 := hcurve3.trans hcurve.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
        · refine ⟨Point.some u v hQ,?_⟩
          simpa only [hplus] using htrue
        · refine ⟨-Point.some u v hQ,?_⟩
          rw [neg_nsmul,htrue,Point.neg_some]
          have hneg : E.toAffine.negY x y3 = y := by
            rw [hE]
            simp [WeierstrassCurve.Affine.negY,hminus]
          simpa only [hneg]

#print axioms congruent_algclosed_tripling
end Actual
end GPT6OddPrimeDivision
