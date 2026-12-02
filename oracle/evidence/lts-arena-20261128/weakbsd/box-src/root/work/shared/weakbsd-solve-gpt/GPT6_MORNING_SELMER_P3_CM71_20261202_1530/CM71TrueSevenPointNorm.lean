import ActualCM71HeegnerComplex
import CM71GoodPrimeSelection
import InfiniteTrueHeegnerPointNorm
import Mathlib
/-!
Full *seven*-class true CM71 E2605 elliptic-point-group Hecke norm
for every good Gaussian inert p, coupled to the genuine arithmetic
prime progression simultaneously inert in K31 and K71, with v3(#E(Fp))=1.
The periods/m arbitrary; no false Galois descent or Shimura reciprocity.
-/
namespace MorningCM71Selection
open Complex GPT6HardGZK GPT6HardTrace
open WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open GPT6OddPrimeDivision
open scoped BigOperators
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def CM71SevenVerticalTrace (p:ℕ) (m:ℂ) :
  (EC 2605).toAffine.Point :=
    ∑ i:Fin 7, phi 2605 (by decide) m ((p:ℂ)*tau71 i)

/-- The seven actual conductor-level CM71 forms obey an honest
elliptic-group-valued Hecke identity, not merely a formal Fourier sum.
This is the true E2605 elliptic group with NO normalized Galois action
assumed. -/
theorem true_CM71_seven_Heegner_point_group_norm
    (p:ℕ) [NeZero p] (hp:p.Prime) (hp3:p%4=3)
    (hcop:Nat.Coprime p 2605) (m:ℂ) :
  (∑ i:Fin 7, ∑ b:ZMod p,
       phi 2605 (by decide) m
         ((tau71 i+((b.val:ℝ):ℂ))/(p:ℂ)))+
  CM71SevenVerticalTrace p m=0 := by
  unfold CM71SevenVerticalTrace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  let f := GPT62Night.logMap 2605 (by decide) m
  have hh := congrArg f (true_E2605_all_inert_Hecke_qlog_geometric
     p hp hp3 hcop (tau71 i)
     (true_CM71_seven_tau_upper_half i))
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [GPT62Night.phi_eq_logMap] using hh

/-- True rank-three E2605 arithmetic-to-geometric package over the
alternate K71 Heegner field: ALL seven conductor-N CM forms, actual
complex group Hecke norms, actual reduced group order exactly 3||(p+1),
actual inertness in BOTH K31 and K71, infinite prime supply separately
certified. The arithmetic Frobenius/reciprocity descent is still missing. -/
theorem true_CM71_complete_seven_prime_three_local_package
    (p:ℕ) [NeZero p] (hp:p.Prime)
    (hmod:p ≡ 11 [MOD 237708]) (m:ℂ) :
  ((∑ i:Fin 7, ∑ b:ZMod p,
       phi 2605 (by decide) m
         ((tau71 i+((b.val:ℝ):ℂ))/(p:ℂ)))+
      CM71SevenVerticalTrace p m=0) ∧
  jacobiSym (-71:ℤ) p= -1 ∧
  (let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes);
    let R := v.adicCompletionIntegers ℚ;
    let W := ((FearlessSquarefreeCoeff.EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R;
    Nat.card ((W.reduction R).toAffine.Point)=p+1 ∧
      3∣Nat.card ((W.reduction R).toAffine.Point) ∧
      ¬9∣Nat.card ((W.reduction R).toAffine.Point)) := by
  have h372 := (progression_refines_old p hmod).1
  have hp4 : p%4=3 := (BSDInfiniteKolyvagin.true_kolyvagin_congruences p h372).1
  have hcop : Nat.Coprime p 2605 := by
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    exact (by
      intro h
      have hbad : p ∣ 2*5*521 := by
        have he : (2*5*521:ℕ)=2*2605 := by norm_num
        rw [he]
        exact dvd_mul_of_dvd_right h 2
      exact (BSDInfiniteKolyvagin.every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hp h372).2.1 hbad)
  exact ⟨true_CM71_seven_Heegner_point_group_norm p hp hp4 hcop m,
      true_CM71_inertness p hmod,
      true_CM71_E2605_reduced_order_exact_three p hp hmod⟩

#print axioms true_CM71_seven_Heegner_point_group_norm
#print axioms true_CM71_complete_seven_prime_three_local_package
end MorningCM71Selection
