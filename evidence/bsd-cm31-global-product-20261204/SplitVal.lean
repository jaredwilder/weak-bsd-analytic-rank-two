import SplitAbstract
namespace BSDExcept
open BSDLift IsDedekindDomain IsDiscreteValuationRing WithZero GPT6CM31TrueMaximalOrderBridge GPT6CM31AllInert
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (p:ℕ) (hp:p.Prime) (e:(OK ⧸ IK p) ≃+* (ZMod p×ZMod p))

theorem split_factor :
    IK p=(qSplitPlace p hp e true).asIdeal*(qSplitPlace p hp e false).asIdeal := by
  let V:=qSplitPlace p hp e true
  let W:=qSplitPlace p hp e false
  have hne:V.asIdeal≠W.asIdeal := fun h=>qSplitPlace_distinct p hp e (HeightOneSpectrum.ext h)
  have hc:V.asIdeal⊔W.asIdeal=⊤ := by
    by_contra ht
    have hV:=V.isMaximal.eq_of_le ht le_sup_left
    have hW:=W.isMaximal.eq_of_le ht le_sup_right
    exact hne (hV.trans hW.symm)
  rw [Ideal.mul_eq_inf_of_coprime hc,←qSplitMap_ker p e]
  ext a
  change a∈RingHom.ker (qSplitMap p e) ↔ a∈V.asIdeal⊓W.asIdeal
  rw [RingHom.mem_ker,Ideal.mem_inf]
  change qSplitMap p e a=0 ↔ a∈RingHom.ker (qSplitEval p e true) ∧ a∈RingHom.ker (qSplitEval p e false)
  rw [RingHom.mem_ker,RingHom.mem_ker]
  change qSplitMap p e a=0 ↔ (qSplitMap p e a).1=0 ∧ (qSplitMap p e a).2=0
  exact ⟨fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h=>Prod.ext h.1 h.2⟩

theorem count_other (V W:HeightOneSpectrum OK) (hne:V≠W) :
    (Associates.mk V.asIdeal).count (Associates.mk W.asIdeal).factors=0 := by
  classical
  apply Nat.eq_zero_of_not_pos
  intro h
  have hh : @LE.le (Associates (Ideal OK)) Associates.instPreorder.toLE ((Associates.mk V.asIdeal)^1) (Associates.mk W.asIdeal) :=
    (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr W.ne_bot) V.associates_irreducible).mpr h
  rw [pow_one,Associates.mk_le_mk_iff_dvd,Ideal.dvd_iff_le] at hh
  exact hne (HeightOneSpectrum.ext (W.isMaximal.eq_of_le V.isPrime.ne_top hh).symm)

theorem split_global_val (b:Bool) :
    (qSplitPlace p hp e b).intValuation (p:OK)=exp (-1:ℤ) := by
  classical
  rw [HeightOneSpectrum.intValuation_if_neg _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  change exp (-((Associates.mk (qSplitPlace p hp e b).asIdeal).count (Associates.mk (IK p)).factors:ℤ))=_
  rw [split_factor p hp e,←Associates.mk_mul_mk,Associates.count_mul
    (Associates.mk_ne_zero.mpr (qSplitPlace p hp e true).ne_bot)
    (Associates.mk_ne_zero.mpr (qSplitPlace p hp e false).ne_bot)
    (qSplitPlace p hp e b).associates_irreducible]
  cases b
  · rw [Associates.count_self (qSplitPlace p hp e false).associates_irreducible,
      count_other _ _ (Ne.symm (qSplitPlace_distinct p hp e))]
    simp
  · rw [Associates.count_self (qSplitPlace p hp e true).associates_irreducible,
      count_other _ _ (qSplitPlace_distinct p hp e)]
    simp

theorem split_complete_val (b:Bool) :
    let V:=qSplitPlace p hp e b
    HeightOneSpectrum.valuation (BSDLift.Fv V) (maximalIdeal (BSDLift.Rv V)) (p:BSDLift.Fv V)=exp (-1:ℤ) :=
  completion_nat_of_global _ p (split_global_val p hp e b)

#print axioms split_factor
#print axioms split_global_val
#print axioms split_complete_val
end
end BSDExcept
