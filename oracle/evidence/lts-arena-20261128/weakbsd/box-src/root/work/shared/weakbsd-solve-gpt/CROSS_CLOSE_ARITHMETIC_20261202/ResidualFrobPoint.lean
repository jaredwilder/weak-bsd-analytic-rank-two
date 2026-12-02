import ResidualFrob
/-! Genuine finite-characteristic Frobenius on the actual reduced
Weierstrass points. The square identity is proved on 3-torsion;
it is NOT asserted on the entire geometric group. -/
namespace CrossCloseArithmetic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd CrossCloseKummerFp
noncomputable section
variable (F:Type) [Field F] [DecidableEq F] (l:ℕ) [Fact l.Prime] [CharP F l]
local instance : ExpChar F l := .prime Fact.out
local instance : Algebra (ZMod l) F := ZMod.algebra F l

def frobAlg : F →ₐ[ZMod l] F where
  __ := frobenius F l
  commutes' z := cast_frob_fixed l z

abbrev Wl (b:ZMod l) := (curve b).toAffine
def frobPoint (b:ZMod l) : ((Wl l b).baseChange F).Point →+ ((Wl l b).baseChange F).Point :=
  Point.map (W':=Wl l b) (frobAlg F l)

theorem frobPoint_squared_on_three (hl:l%12=11) (b:ZMod l) (hb:b≠0)
    (P:((Wl l b).baseChange F).Point) (hp:3 • P=0) :
    frobPoint F l b (frobPoint F l b P)=P := by
  cases P with
  | zero => change frobPoint F l b (frobPoint F l b 0)=0; rw [map_zero,map_zero]
  | some x y h =>
    have h2:(2:F)≠0 := by
      intro hz
      have hd:l∣2 := (CharP.cast_eq_zero_iff F l 2).mp hz
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have hc : (Wl l b).baseChange F=(curve (algebraMap (ZMod l) F b)).toAffine :=
      by ext <;> simp [Wl,curve,WeierstrassCurve.baseChange]
    have hp' : psi (algebraMap (ZMod l) F b) x=0 := by
      have aux : ∀ h' : ((Wl l b).baseChange F).Nonsingular x y,
          3 • (Point.some x y h')=0 → psi (algebraMap (ZMod l) F b) x=0 := by
        rw [hc]
        intro h' hP
        exact three_torsion_poly _ x y h' hP h2
      exact aux h hp
    have hy : y^2=x^3-algebraMap (ZMod l) F b*x := by
      have hh:=h.1
      rw [hc,Affine.equation_iff] at hh
      simpa [curve,sub_eq_add_neg] using hh
    obtain ⟨hx',hy'⟩:=residual_coordinates_fixed l hl b hb x y hp' hy
    simp only [frobPoint,Point.map_some,Point.some.injEq]
    change (x^l)^l=x ∧ (y^l)^l=y
    rw [←pow_mul,←pow_mul,←pow_two]
    exact ⟨hx',hy'⟩

theorem frobPoint_squared_neg_mul_on_three (hl:l%12=11) (b:ZMod l) (hb:b≠0)
    (P:((Wl l b).baseChange F).Point) (hp:3 • P=0) :
    frobPoint F l b (frobPoint F l b P)= -(l • P) := by
  rw [frobPoint_squared_on_three F l hl b hb P hp]
  have hdiv:3∣l+1 := by omega
  obtain ⟨k,hk⟩:=hdiv
  have he:(l+1) • P=0 := by
    rw [hk,mul_nsmul,hp,nsmul_zero]
  rw [add_nsmul,one_nsmul] at he
  exact eq_neg_of_add_eq_zero_right he

#print axioms frobPoint_squared_on_three
#print axioms frobPoint_squared_neg_mul_on_three
end
end CrossCloseArithmetic
