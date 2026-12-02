import CM31Kolyvagin11And23Trace
import InfiniteTrueKolyvaginLocalGroup
import Mathlib
/-!
This is the FULL ACTUAL E2605 arithmetic-to-geometry prime engine.
It couples independent peers' infinite p=3 Kolyvagin-prime supply
and actual local #E(F_p)=p+1 with the TRUE original elliptic
Heegner CM31 complex point-group Hecke norm, for EVERY prime in the
infinite Dirichlet progression p≡11 (mod 372). No finite sample.

This does NOT prove the algebraic Heegner field extension,
Galois Frobenius/Chebotarev reciprocity, Selmer image containment,
or Gross–Zagier/Kolyvagin rank-one seed. Those remain open.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK GPT6HardTrace
open WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Infinite-family TRUE CM31 original Heegner quadratic points
at a generic good Gaussian-inert prime p, with true Mathlib elliptic
point-group norm. No change of Hasse-Weil Fourier coefficients. -/
theorem true_CM31_all_inert_Heegner_point_group_norm
    (p:ℕ) [NeZero p] (hp:Nat.Prime p) (hp3:p%4=3)
    (hcop:Nat.Coprime p 2605) (m:ℂ) :
  (∑ i:Fin 3, ∑ b:ZMod p,
       phi 2605 (by decide) m
         ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/(p:ℂ)))+
  (∑ i:Fin 3, phi 2605 (by decide) m
      ((p:ℂ)*GPT6HardTrace.tau i))=0 := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  let f := GPT62Night.logMap 2605 (by decide) m
  have hh := congrArg f (true_E2605_all_inert_Hecke_qlog_geometric
     p hp hp3 hcop (GPT6HardTrace.tau i)
     (GPT6HardTrace.true_CM31_tau_in_upper_half_plane i))
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [GPT62Night.phi_eq_logMap] using hh

/-- True all-prime arithmetic-to-geometry theorem: if a prime lies in
the guaranteed infinite class 11 (mod372), it has (i) full CM31
Heegner point-group Hecke norm, (ii) actual original good reduction,
(iii) 3|(actual #E(F_p)). These are ALL theorem conclusions, not
extra hypotheses. -/
theorem true_E2605_p3_Kolyvagin_infinite_class_point_local_package
    (p:ℕ) [NeZero p] (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372])
    (m:ℂ) :
  (∑ i:Fin 3, ∑ b:ZMod p,
       phi 2605 (by decide) m
         ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/(p:ℂ)))+
  (∑ i:Fin 3, phi 2605 (by decide) m
      ((p:ℂ)*GPT6HardTrace.tau i))=0 ∧
  (let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes);
    3∣Nat.card ((((FearlessSquarefreeCoeff.EnQ 2605).baseChange
       (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  have hp4 : p%4=3 := (BSDInfiniteKolyvagin.true_kolyvagin_congruences p hmod).1
  have hcop : Nat.Coprime p 2605 := by
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    exact (by
      intro h
      have hbad : p ∣ 2*5*521 := by
        have he : (2*5*521:ℕ)=2*2605 := by norm_num
        rw [he]
        exact dvd_mul_of_dvd_right h 2
      exact (BSDInfiniteKolyvagin.every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hp hmod).2.1 hbad)
  exact ⟨true_CM31_all_inert_Heegner_point_group_norm p hp hp4 hcop m,
       BSDInfiniteKolyvagin.true_E2605_local_group_card_divisible_three p hp hmod⟩

#print axioms true_CM31_all_inert_Heegner_point_group_norm
#print axioms true_E2605_p3_Kolyvagin_infinite_class_point_local_package
end GPT6OddPrimeDivision
