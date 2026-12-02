import ExactThreeEigenspace
import Mathlib
/-!
Canonical direct product decomposition of the *actual* Mordell-Weil
mod-3 quotient over Q(sqrt(-31)), with exact Galois ± subgroups.
The plus factor is proved isomorphic to the rational quotient.
-/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
variable (E:Affine ℚ)

def BPlus : AddSubgroup (BQ E) where
  carrier := {x | sigmaQuot E x=x}
  zero_mem' := map_zero _
  add_mem' := by intro x y hx hy; change sigmaQuot E (x+y)=x+y; change sigmaQuot E x=x at hx; change sigmaQuot E y=y at hy; rw [map_add,hx,hy]
  neg_mem' := by intro x hx; change sigmaQuot E (-x)= -x; change sigmaQuot E x=x at hx; rw [map_neg,hx]

def BMinus : AddSubgroup (BQ E) where
  carrier := {x | sigmaQuot E x= -x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change sigmaQuot E (x+y)=-(x+y); change sigmaQuot E x= -x at hx; change sigmaQuot E y= -y at hy; rw [map_add,hx,hy,neg_add_rev,add_comm]
  neg_mem' := by intro x hx; change sigmaQuot E (-x)= -(-x); change sigmaQuot E x= -x at hx; rw [map_neg,hx]

def projPlus : BQ E →+ BPlus E where
  toFun x := ⟨2 • (x+sigmaQuot E x),by
    change sigmaQuot E (2 • (x+sigmaQuot E x))=2 • (x+sigmaQuot E x)
    rw [map_nsmul,map_add,sigmaQuot_involutive,add_comm]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    change 2 • (x+y+sigmaQuot E (x+y)) =
      2 • (x+sigmaQuot E x)+2 • (y+sigmaQuot E y)
    rw [map_add,nsmul_add,nsmul_add,nsmul_add,nsmul_add]
    abel

def projMinus : BQ E →+ BMinus E where
  toFun x := ⟨2 • (x-sigmaQuot E x),by
    change sigmaQuot E (2 • (x-sigmaQuot E x))=-(2 • (x-sigmaQuot E x))
    rw [map_nsmul,map_sub,sigmaQuot_involutive,
      show sigmaQuot E x-x=-(x-sigmaQuot E x) by abel, neg_nsmul]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    change 2 • (x+y-sigmaQuot E (x+y)) =
      2 • (x-sigmaQuot E x)+2 • (y-sigmaQuot E y)
    rw [map_add,nsmul_sub,nsmul_sub,nsmul_sub]
    abel

def decompHom : BQ E →+ BPlus E × BMinus E := (projPlus E).prod (projMinus E)

def recombine : BPlus E × BMinus E →+ BQ E :=
  { toFun := fun x => x.1.val+x.2.val
    map_zero' := by simp
    map_add' := by intro x y; change _ + _ + (_ + _) = (_ + _) + (_ + _); abel }

theorem recombine_decomp (x:BQ E) : recombine E (decompHom E x)=x := by
  change 2 • (x+sigmaQuot E x)+2 • (x-sigmaQuot E x)=x
  have h := mod_three_galois_eigenspace_decomposition E x
  rw [nsmul_add,nsmul_sub]
  have he:2 • x+2 • x = 4 • x := by rw [show (4:ℕ)=2+2 by decide,add_nsmul]
  calc
    _ = 2 • x+2 • x := by abel
    _ = 4 • x := he
    _ = x := quotient_four_eq_one E x

theorem decomp_recombine (z:BPlus E × BMinus E) : decompHom E (recombine E z)=z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=z
  apply Prod.ext
  · apply Subtype.ext
    change 2 • (a+b+sigmaQuot E (a+b))=a
    rw [map_add,ha,hb]
    have he: a+b+(a+-b)=(2:ℕ) • a := by rw [two_nsmul]; abel
    rw [he,←mul_nsmul]
    exact quotient_four_eq_one E a
  · apply Subtype.ext
    change 2 • (a+b-sigmaQuot E (a+b))=b
    rw [map_add,ha,hb]
    have he: a+b-(a+-b)=(2:ℕ) • b := by rw [two_nsmul]; abel
    rw [he,←mul_nsmul]
    exact quotient_four_eq_one E b

noncomputable def actualQuadraticDirectProduct : BQ E ≃+ BPlus E × BMinus E :=
  AddEquiv.ofBijective (decompHom E) ⟨
    fun x y h => by
      have hh:=congrArg (recombine E) h
      simpa only [recombine_decomp] using hh,
    fun z => ⟨recombine E z,decomp_recombine E z⟩⟩

noncomputable def rationalPlusHom : AQ E →+ BPlus E where
  toFun x := ⟨quotientEmb31 E x,sigmaQuot_rational E x⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; exact map_add (quotientEmb31 E) x y

noncomputable def rationalPlusEquiv : AQ E ≃+ BPlus E :=
  AddEquiv.ofBijective (rationalPlusHom E)
    ⟨fun x y h => quotientEmb31_injective E (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y,hy⟩ := (sigmaQuot_fixed_iff_rational E x.val).mp x.property
        exact ⟨y,Subtype.ext hy⟩⟩

/-- Actual E2605's 3-primary Mordell-Weil quotient splits as the
27-element rational factor times the genuine minus factor. -/
theorem E2605_K31_mod_three_rational_plus_minus :
    Nonempty (BQ E2605 ≃+ AQ E2605 × BMinus E2605) ∧
      Nat.card (AQ E2605)=27 := by
  refine ⟨⟨(actualQuadraticDirectProduct E2605).trans
     ((rationalPlusEquiv E2605).symm.prodCongr (AddEquiv.refl _))⟩,
     E2605_mod_three_card_exact⟩

#print axioms recombine_decomp
#print axioms decomp_recombine
#print axioms actualQuadraticDirectProduct
#print axioms rationalPlusEquiv
#print axioms E2605_K31_mod_three_rational_plus_minus
end
end BSDQuadraticFixed
