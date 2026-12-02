import CM71PrimeSeven
import Mathlib
/-! True O_-71 integral domain and multiplicative positive arithmetic norm. -/
namespace MorningCM71PrimeSeven
open GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def conj71 (x:CMOrder71) : CMOrder71 := ⟨x.re+x.im,-x.im⟩
def norm71 (x:CMOrder71) : ℤ := x.re^2+x.re*x.im+18*x.im^2

theorem norm71_mul (x y:CMOrder71) : norm71 (x*y)=norm71 x*norm71 y := by
  simp only [norm71,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem norm71_conjugate (x:CMOrder71) :
  x*conj71 x=(norm71 x:CMOrder71) := by
  apply QuadraticAlgebra.ext
  · change x.re*(x.re+x.im)+(-18)*x.im*(-x.im)=norm71 x
    dsimp [norm71]
    ring
  · change x.re*(-x.im)+x.im*(x.re+x.im)+1*x.im*(-x.im)=0
    ring

theorem norm71_square (x:CMOrder71) :
  4*norm71 x=(2*x.re+x.im)^2+71*x.im^2 := by
  simp [norm71]
  ring

theorem norm71_nonnegative (x:CMOrder71) : 0≤norm71 x := by
  have hh:=norm71_square x
  nlinarith [sq_nonneg (2*x.re+x.im),sq_nonneg x.im]

theorem norm71_not_two (x:CMOrder71) : norm71 x≠2 := by
  intro hx
  have hh:=norm71_square x
  have hsq: (2*x.re+x.im)^2+71*x.im^2=8 := by omega
  have him: x.im=0 := by
    by_contra hn
    have hl: x.im≤-1 ∨ 1≤x.im := by omega
    rcases hl with hneg|hpos
    · nlinarith [sq_nonneg (2*x.re+x.im)]
    · nlinarith [sq_nonneg (2*x.re+x.im)]
  have hre: x.re^2=2 := by
    simp [norm71,him] at hx
    nlinarith
  have hlo: -1≤x.re := by nlinarith
  have hhi: x.re≤1 := by nlinarith
  interval_cases x.re <;> norm_num at hre

theorem norm71_eq_zero_iff_zero (z:CMOrder71) : norm71 z=0 ↔ z=0 := by
  constructor
  · intro hn
    have hs:=norm71_square z
    rw [hn] at hs
    have hsq: z.im^2=0 := by
      nlinarith [sq_nonneg (2*z.re+z.im)]
    have him:z.im=0 := by nlinarith
    have hre:z.re=0 := by rw [him] at hs; nlinarith
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_zero] using hre
    · simpa only [QuadraticAlgebra.im_zero] using him
  · rintro rfl
    norm_num [norm71]

instance : NoZeroDivisors CMOrder71 where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y hxy
    have hn: norm71 x*norm71 y=0 := by
      rw [←norm71_mul,hxy]
      norm_num [norm71]
    rcases mul_eq_zero.mp hn with hx|hy
    · exact Or.inl ((norm71_eq_zero_iff_zero x).mp hx)
    · exact Or.inr ((norm71_eq_zero_iff_zero y).mp hy)
instance : IsDomain CMOrder71 := NoZeroDivisors.to_isDomain _

theorem norm71_unit_of_one (x:CMOrder71) (hn:norm71 x=1) : IsUnit x := by
  have he: x*conj71 x=1 := by rw [norm71_conjugate,hn]; norm_num
  exact isUnit_iff_exists_inv.mpr ⟨conj71 x,he⟩

theorem norm71_plus_ten : norm71 (omega71+10)=128 := by decide +kernel

theorem plus_ten_nonzero : omega71+10≠0 := by
  intro h
  have hn := congrArg norm71 h
  rw [norm71_plus_ten] at hn
  norm_num [norm71] at hn

#print axioms norm71_mul
#print axioms norm71_not_two
#print axioms norm71_eq_zero_iff_zero
#print axioms norm71_plus_ten
end MorningCM71PrimeSeven
