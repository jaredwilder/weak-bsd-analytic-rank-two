import LocalComparison
/-! Exact residual square-Frobenius identity at every prime l=11 mod12.
All coordinate calculations are over the actual field, not a surrogate
matrix representation. -/
namespace CrossCloseArithmetic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
variable {F:Type} [Field F] [DecidableEq F]

theorem three_torsion_poly (b x y:F)
    (h:(curve b).toAffine.Nonsingular x y)
    (ht:3 • (Point.some x y h)=0) (h2:(2:F)≠0) :
    psi b x=0 := by
  let W:=(curve b).toAffine
  have hn : y≠W.negY x y := by
    intro he
    rw [three_nsmul,Point.add_self_of_Y_eq he,add_zero] at ht
    exact Point.some_ne_zero h ht
  have hy : y≠0 := by
    intro hz
    apply hn
    simp [W,curve,Affine.negY,hz]
  have hdouble : Point.some x y h+Point.some x y h= -Point.some x y h := by
    apply eq_neg_of_add_eq_zero_left
    simpa [three_nsmul,add_assoc] using ht
  rw [Point.add_self_of_Y_ne hn,Point.neg_some,Point.some.injEq] at hdouble
  have hx:=hdouble.1
  have hsl : W.slope x x y y=(3*x^2-b)/(2*y) := by
    rw [Affine.slope_of_Y_ne rfl hn]
    simp [W,curve,Affine.negY]
    ring_nf
  change W.addX x x (W.slope x x y y)=x at hx
  rw [hsl] at hx
  simp [W,curve,Affine.addX] at hx
  field_simp [hy,h2] at hx
  have he : y^2=x^3-b*x := by
    have hh:=h.1
    rw [Affine.equation_iff] at hh
    simpa [curve,sub_eq_add_neg] using hh
  unfold psi
  linear_combination -hx-12*x*he

theorem square_three_mod_prime (l:ℕ) [Fact l.Prime] (hl:l%12=11) :
    IsSquare (3:ZMod l) := by
  have h4:l%4=3 := by omega
  have h3:l%3=2 := by omega
  have hj : jacobiSym (l:ℤ) 3= -1 := by
    have hm : (l:ℤ)%3=2 := by exact_mod_cast h3
    rw [jacobiSym.mod_left]
    change jacobiSym ((l:ℤ)%3) 3 = -1
    rw [hm]
    norm_num
  have hh:=jacobiSym.quadratic_reciprocity_three_mod_four (a:=3) (b:=l) (by decide) h4
  rw [hj,neg_neg] at hh
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hh

section Char
variable (l:ℕ) [Fact l.Prime] [CharP F l]
local instance : ExpChar F l := .prime Fact.out
local instance : Algebra (ZMod l) F := ZMod.algebra F l

theorem cast_frob_fixed (z:ZMod l) : (algebraMap (ZMod l) F z)^l=algebraMap _ _ z := by
  rw [←map_pow,ZMod.pow_card]

theorem pow_square_from_small_power (k:ℕ) (z:F) (hl:0<l)
    (hk:k∣l+1) (hz:(z^k)^l=z^k) : z^(l^2)=z := by
  by_cases h0:z=0
  · rw [h0,zero_pow (by positivity)]
  have he : (z^k)^(l-1)=1 := by
    apply mul_right_cancel₀ (pow_ne_zero _ h0)
    rw [←pow_succ,show l-1+1=l by omega,hz,one_mul]
  obtain ⟨m,hm⟩:=hk
  have hnum : l^2=k*((l-1)*m)+1 := by
    have ha : l-1+1=l := by omega
    calc
      l^2=(l-1)*(l+1)+1 := by
        cases l with
        | zero => omega
        | succ n => simp only [Nat.succ_sub_one]; ring
      _=k*((l-1)*m)+1 := by rw [hm]; ring
  rw [hnum,pow_succ,pow_mul,pow_mul,he,one_pow,one_mul]

theorem residual_coordinates_fixed (hl:l%12=11) (b0:ZMod l) (hb0:b0≠0)
    (x y:F) (hx:psi (algebraMap (ZMod l) F b0) x=0)
    (hy:y^2=x^3-(algebraMap (ZMod l) F b0)*x) :
    x^(l^2)=x ∧ y^(l^2)=y := by
  let b:=algebraMap (ZMod l) F b0
  have hb : b≠0 := by
    intro h
    apply hb0
    apply (algebraMap (ZMod l) F).injective
    simpa [b] using h
  have h2:(2:F)≠0 := by
    intro h
    have hd: l∣2 := (CharP.cast_eq_zero_iff F l 2).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have h3:(3:F)≠0 := by
    intro h
    have hd: l∣3 := (CharP.cast_eq_zero_iff F l 3).mp h
    have := Nat.le_of_dvd (by decide : 0<3) hd
    omega
  let r:=3*(x^2-b)/(2*b)
  have hr:r^2=3 := by
    dsimp [r]
    field_simp [h2,hb]
    change psi b x=0 at hx
    unfold psi at hx
    linear_combination hx
  obtain ⟨s,hs⟩:=square_three_mod_prime l hl
  have hs' : (algebraMap (ZMod l) F s)^2=3 := by
    rw [←map_pow,pow_two,←hs]
    exact map_ofNat _ _
  have hrF : r^l=r := by
    have he:r^2=(algebraMap (ZMod l) F s)^2 := hr.trans hs'.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · rw [he,cast_frob_fixed]
    · rw [he]
      change frobenius F l (-algebraMap (ZMod l) F s)=_
      rw [map_neg,frobenius_def,cast_frob_fixed]
  have hxb : x^2=b+(2*b/3)*r := by
    dsimp [r]
    field_simp [h2,h3,hb]
    <;> ring
  have hbF:b^l=b:=cast_frob_fixed l b0
  let Fr:=frobenius F l
  have hxF : (x^2)^l=x^2 := by
    change Fr (x^2)=x^2
    rw [hxb,map_add,map_mul,map_div₀,map_mul]
    change b^l+(2:F)^l*b^l/(3:F)^l*r^l=_
    rw [hbF,hrF]
    have htwo : (2:F)^l=2 := by
      change Fr 2=2
      exact map_ofNat _ _
    have hthree : (3:F)^l=3 := by
      change Fr 3=3
      exact map_ofNat _ _
    rw [htwo,hthree]
  have hxl : x^l=x ∨ x^l= -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←pow_mul,show l*2=2*l by ring,pow_mul,hxF]
  have hyF : (y^4)^l=y^4 := by
    change Fr (y^4)=y^4
    have hy' : y^4=(x^3-b*x)^2 := by
      rw [show y^4=(y^2)^2 by ring,hy]
    rw [hy',map_pow,map_sub,map_pow,map_mul]
    change ((x^l)^3-b^l*x^l)^2=(x^3-b*x)^2
    rw [hbF]
    rcases hxl with h|h <;> rw [h] <;> ring
  exact ⟨pow_square_from_small_power l 2 x (by omega) (by omega) hxF,
    pow_square_from_small_power l 4 y (by omega) (by omega) hyF⟩

end Char
#print axioms three_torsion_poly
#print axioms square_three_mod_prime
#print axioms pow_square_from_small_power
#print axioms residual_coordinates_fixed
end CrossCloseArithmetic
