import InertProduct
/-! Classify the two actual primes at a split good rational prime in K31. -/
namespace BSDLift
open IsDedekindDomain GPT6CM31TrueMaximalOrderBridge GPT6CM31AllInert
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

def splitEquiv {F:Type*} [Field F] (d:F) (hd:d^2=(-31:F)) (h2:(2:F)≠0) (hd0:d≠0) :
    QuadraticAlgebra F (-31) 0 ≃+* (F×F) where
  toFun z := (z.re+d*z.im,z.re-d*z.im)
  invFun z := ⟨(z.1+z.2)/2,(z.1-z.2)/(2*d)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> dsimp <;> field_simp [h2,hd0] <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [h2,hd0] <;> ring
  map_add' x y := by
    apply Prod.ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,Prod.fst_add,Prod.snd_add] <;> ring
  map_mul' x y := by
    apply Prod.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,Prod.fst_mul,Prod.snd_mul] <;>
      (try dsimp) <;> linear_combination -(x.im*y.im)*hd

variable (p:ℕ) (hp:p.Prime) (d:ZMod p) (hd:d^2=(-31:ZMod p)) (h2:(2:ZMod p)≠0) (hd0:d≠0)
def splitQuot : (OK ⧸ IK p) ≃+* (ZMod p×ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).trans
    ((discEquiv h2).trans (splitEquiv d hd h2 hd0))

def splitMap : OK→+*(ZMod p×ZMod p) :=
  (splitQuot p hp d hd h2 hd0).toRingHom.comp (Ideal.Quotient.mk (IK p))

theorem splitMap_surj : Function.Surjective (splitMap p hp d hd h2 hd0) :=
  (splitQuot p hp d hd h2 hd0).surjective.comp Ideal.Quotient.mk_surjective

theorem splitMap_ker : RingHom.ker (splitMap p hp d hd h2 hd0)=IK p := by
  ext a
  rw [RingHom.mem_ker,←Ideal.Quotient.eq_zero_iff_mem]
  change (splitQuot p hp d hd h2 hd0) ((Ideal.Quotient.mk (IK p)) a)=0 ↔ _
  rw [←map_zero (splitQuot p hp d hd h2 hd0), (splitQuot p hp d hd h2 hd0).injective.eq_iff]

def splitEval (b:Bool) : OK→+*ZMod p :=
  (if b then RingHom.fst _ _ else RingHom.snd _ _).comp (splitMap p hp d hd h2 hd0)

theorem splitEval_surj (b:Bool) : Function.Surjective (splitEval p hp d hd h2 hd0 b) := by
  cases b
  · exact Prod.snd_surjective.comp (splitMap_surj p hp d hd h2 hd0)
  · exact Prod.fst_surjective.comp (splitMap_surj p hp d hd h2 hd0)

def splitPlace (b:Bool) : HeightOneSpectrum OK := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨RingHom.ker (splitEval p hp d hd h2 hd0 b),RingHom.ker_isPrime _,?_⟩
  intro hbot
  have hm : (p:OK)∈RingHom.ker (splitEval p hp d hd h2 hd0 b) := by
    rw [RingHom.mem_ker,map_natCast]; simp
  rw [hbot] at hm
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) (show (p:OK)=0 from hm)

theorem splitPlace_distinct :
    splitPlace p hp d hd h2 hd0 true ≠ splitPlace p hp d hd h2 hd0 false := by
  intro h
  obtain ⟨a,ha⟩ := splitMap_surj p hp d hd h2 hd0 (0,1)
  have ht : a ∈ (splitPlace p hp d hd h2 hd0 true).asIdeal := by
    change a∈RingHom.ker (splitEval p hp d hd h2 hd0 true)
    rw [RingHom.mem_ker]
    change (splitMap p hp d hd h2 hd0 a).1=0
    rw [ha]
  rw [h] at ht
  change a∈RingHom.ker (splitEval p hp d hd h2 hd0 false) at ht
  rw [RingHom.mem_ker] at ht
  change (splitMap p hp d hd h2 hd0 a).2=0 at ht
  rw [ha] at ht
  letI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero ht

theorem splitPlace_exhaustive (v:HeightOneSpectrum OK) (hv:(p:OK)∈v.asIdeal) :
    v=splitPlace p hp d hd h2 hd0 true ∨ v=splitPlace p hp d hd h2 hd0 false := by
  letI : Fact p.Prime := ⟨hp⟩
  let f:=splitMap p hp d hd h2 hd0
  have hs:=splitMap_surj p hp d hd h2 hd0
  have hk:RingHom.ker f≤v.asIdeal := by
    change RingHom.ker (splitMap p hp d hd h2 hd0)≤v.asIdeal
    rw [splitMap_ker]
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
    change f a∈Ideal.prod ⊥ ⊤ ↔ a∈RingHom.ker (splitEval p hp d hd h2 hd0 true)
    rw [RingHom.mem_ker]
    simp [splitEval,f]
  · letI : I.IsPrime := hI
    rw [Ideal.eq_bot_of_prime I] at hIeq
    right
    apply HeightOneSpectrum.ext
    rw [←hback,hIeq]
    ext a
    change f a∈Ideal.prod ⊤ ⊥ ↔ a∈RingHom.ker (splitEval p hp d hd h2 hd0 false)
    rw [RingHom.mem_ker]
    simp [splitEval,f]

def splitResidue (b:Bool) :
    ZMod p ≃+* IsLocalRing.ResidueField (BSDLift.Rv (splitPlace p hp d hd h2 hd0 b)) :=
  (RingHom.quotientKerEquivOfSurjective (splitEval_surj p hp d hd h2 hd0 b)).symm.trans
    (residueEquiv (splitPlace p hp d hd h2 hd0 b))

#print axioms splitPlace_distinct
#print axioms splitPlace_exhaustive
#print axioms splitResidue
end
end BSDLift
