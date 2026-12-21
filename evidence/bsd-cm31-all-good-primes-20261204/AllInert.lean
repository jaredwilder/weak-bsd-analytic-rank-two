import NativeGood
/-! Remove the progression restriction: all good inert primes p>3 in K31. -/
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31AllInert GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

def discEquiv {F:Type*} [Field F] (h2:(2:F)≠0) :
    QuadraticAlgebra F (-8) 1 ≃+* QuadraticAlgebra F (-31) 0 where
  toFun z := ⟨z.re+z.im/2,z.im/2⟩
  invFun z := ⟨z.re-z.im,2*z.im⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> (try dsimp) <;> field_simp [h2] <;> ring
  right_inv z := by
    apply QuadraticAlgebra.ext <;> (try dsimp) <;> field_simp [h2] <;> ring
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;> ring
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> (try dsimp) <;> field_simp [h2] <;> ring

theorem inert_maximal (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1) :
    (IK p).IsMaximal := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (∀ r:ZMod p,r^2≠(-8:ZMod p)+1*r) :=
    ⟨true_CM31_inert_no_polynomial_root p hi⟩
  letI : Field (CM31modp p) := inferInstance
  have hfield : IsField (OK ⧸ IK p) :=
    MulEquiv.isField (Field.toIsField (CM31modp p))
      (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).toMulEquiv
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient (IK p)).mpr hfield

def inertPlace (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1) :
    HeightOneSpectrum OK :=
  ⟨IK p,(inert_maximal p hp hi).isPrime,by
    intro hbot
    have hm : (p:OK)∈IK p := Ideal.mem_span_singleton_self _
    rw [hbot] at hm
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) (show (p:OK)=0 from hm)⟩

theorem inert_unique (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1)
    (v:HeightOneSpectrum OK) (hv:(p:OK)∈v.asIdeal) :
    v=inertPlace p hp hi := by
  apply HeightOneSpectrum.ext
  exact ((inert_maximal p hp hi).eq_of_le v.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hv)).symm

theorem all_inert_residue (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1) (hlarge:3<p) :
    Nonempty (QuadraticAlgebra (ZMod p) (-31) 0 ≃+*
      IsLocalRing.ResidueField (BSDLift.Rv (inertPlace p hp hi))) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2:(2:ZMod p)≠0 := by
    intro he
    exact (not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  exact ⟨(discEquiv h2).symm.trans
    ((true_CM31_actual_ringOfIntegers_modp_ring_equiv p).symm.trans
      (residueEquiv (inertPlace p hp hi)))⟩

#print axioms discEquiv
#print axioms inert_unique
#print axioms all_inert_residue
end
end BSDLift
