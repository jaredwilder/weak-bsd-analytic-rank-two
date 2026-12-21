import CompletionVal
namespace BSDExcept
open BSDLift IsDedekindDomain GPT6CM31TrueMaximalOrderBridge GPT6CM31AllInert
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (p:ℕ) (hp:p.Prime) (e:(OK ⧸ IK p) ≃+* (ZMod p×ZMod p))
def qSplitMap : OK→+*(ZMod p×ZMod p) :=
  (e).toRingHom.comp (Ideal.Quotient.mk (IK p))

theorem qSplitMap_surj : Function.Surjective (qSplitMap p e) :=
  (e).surjective.comp Ideal.Quotient.mk_surjective

theorem qSplitMap_ker : RingHom.ker (qSplitMap p e)=IK p := by
  ext a
  rw [RingHom.mem_ker,←Ideal.Quotient.eq_zero_iff_mem]
  change (e) ((Ideal.Quotient.mk (IK p)) a)=0 ↔ _
  rw [←map_zero (e), (e).injective.eq_iff]

def qSplitEval (b:Bool) : OK→+*ZMod p :=
  (if b then RingHom.fst _ _ else RingHom.snd _ _).comp (qSplitMap p e)

theorem qSplitEval_surj (b:Bool) : Function.Surjective (qSplitEval p e b) := by
  cases b
  · exact Prod.snd_surjective.comp (qSplitMap_surj p e)
  · exact Prod.fst_surjective.comp (qSplitMap_surj p e)

def qSplitPlace (b:Bool) : HeightOneSpectrum OK := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨RingHom.ker (qSplitEval p e b),RingHom.ker_isPrime _,?_⟩
  intro hbot
  have hm : (p:OK)∈RingHom.ker (qSplitEval p e b) := by
    rw [RingHom.mem_ker,map_natCast]; simp
  rw [hbot] at hm
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) (show (p:OK)=0 from hm)

theorem qSplitPlace_distinct :
    qSplitPlace p hp e true ≠ qSplitPlace p hp e false := by
  intro h
  obtain ⟨a,ha⟩ := qSplitMap_surj p e (0,1)
  have ht : a ∈ (qSplitPlace p hp e true).asIdeal := by
    change a∈RingHom.ker (qSplitEval p e true)
    rw [RingHom.mem_ker]
    change (qSplitMap p e a).1=0
    rw [ha]
  rw [h] at ht
  change a∈RingHom.ker (qSplitEval p e false) at ht
  rw [RingHom.mem_ker] at ht
  change (qSplitMap p e a).2=0 at ht
  rw [ha] at ht
  letI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero ht

theorem qSplitPlace_exhaustive (v:HeightOneSpectrum OK) (hv:(p:OK)∈v.asIdeal) :
    v=qSplitPlace p hp e true ∨ v=qSplitPlace p hp e false := by
  letI : Fact p.Prime := ⟨hp⟩
  let f:=qSplitMap p e
  have hs:=qSplitMap_surj p e
  have hk:RingHom.ker f≤v.asIdeal := by
    change RingHom.ker (qSplitMap p e)≤v.asIdeal
    rw [qSplitMap_ker]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hv
  letI : v.asIdeal.IsPrime := v.isPrime
  have hprime := Ideal.map_isPrime_of_surjective hs hk
  have hback : Ideal.comap f (Ideal.map f v.asIdeal)=v.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ hs]
    exact sup_eq_left.mpr hk
  rcases (Ideal.ideal_prod_prime _).mp hprime with ⟨I,hI,hIeq⟩|⟨I,hI,hIeq⟩
  · letI : I.IsPrime := hI
    rw [Ideal.eq_bot_of_prime I] at hIeq
    left
    apply HeightOneSpectrum.ext
    rw [←hback,hIeq]
    ext a
    change f a∈Ideal.prod ⊥ ⊤ ↔ a∈RingHom.ker (qSplitEval p e true)
    rw [RingHom.mem_ker]
    simp [qSplitEval,f]
  · letI : I.IsPrime := hI
    rw [Ideal.eq_bot_of_prime I] at hIeq
    right
    apply HeightOneSpectrum.ext
    rw [←hback,hIeq]
    ext a
    change f a∈Ideal.prod ⊤ ⊥ ↔ a∈RingHom.ker (qSplitEval p e false)
    rw [RingHom.mem_ker]
    simp [qSplitEval,f]

def qSplitResidue (b:Bool) :
    ZMod p ≃+* IsLocalRing.ResidueField (BSDLift.Rv (qSplitPlace p hp e b)) :=
  (RingHom.quotientKerEquivOfSurjective (qSplitEval_surj p e b)).symm.trans
    (residueEquiv (qSplitPlace p hp e b))


#print axioms qSplitPlace_distinct
#print axioms qSplitPlace_exhaustive
#print axioms qSplitResidue
end
end BSDExcept
