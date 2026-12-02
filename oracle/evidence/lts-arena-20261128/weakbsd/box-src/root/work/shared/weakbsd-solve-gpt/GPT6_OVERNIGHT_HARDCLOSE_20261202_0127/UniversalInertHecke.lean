import Mathlib
import Mathlib.Analysis.Fourier.ZMod
/-!
Full all-primes p Hecke eigenvalue-zero identity for genuine untruncated
elliptic logarithm power series, assuming precise coefficient recursion.
This replaces p=7 one-off certificates by a reusable exact general
machine. The arithmetic recurrence and actual CM Galois descent remain
separate and cannot be inferred merely from symmetry.
-/
namespace GPT6OvernightUniversalHecke
open Complex AddChar
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

private theorem tsum_dvd_filter (d:ℕ) (hd:0<d) (f:ℕ→ℂ) :
  (∑' n:ℕ, if d∣n then f n else 0) = ∑' k:ℕ, f (d*k) := by
  let g:ℕ→ℂ := fun n => if d∣n then f n else 0
  have hinj : Function.Injective (fun k:ℕ=>d*k) := by
    intro j k h
    exact Nat.eq_of_mul_eq_mul_left hd h
  have hsup : Function.support g ⊆ Set.range (fun k:ℕ=>d*k) := by
    intro n hn
    have hdn:d∣n := by
      by_contra h
      simp only [g,Function.mem_support,if_neg h] at hn
      exact hn rfl
    obtain ⟨k,hk⟩:=hdn
    exact ⟨k,hk.symm⟩
  have heq := (Function.Injective.tsum_eq hinj hsup).symm
  simpa only [g, dvd_mul_right, if_pos (dvd_mul_right d _)] using heq

/-- Root projector works for EVERY prime p, including composite
moduli too; no p=7 special-case numerical check. -/
theorem exact_pth_roots_filter (p n:ℕ) [NeZero p] :
  (∑ b:ZMod p, (ZMod.stdAddChar b)^n) =
    if p∣n then (p:ℂ) else 0 := by
  have hmod : ((n:ℕ):ZMod p)=0 ↔ p∣n := ZMod.natCast_eq_zero_iff n p
  have hshift (b:ZMod p) :
    (ZMod.stdAddChar.mulShift (n:ZMod p)) b=(ZMod.stdAddChar b)^n := by
    rw [AddChar.mulShift_apply,←map_nsmul_eq_pow]
    congr 1
    simp only [nsmul_eq_mul]
  calc
   (∑ b:ZMod p,(ZMod.stdAddChar b)^n) =
    ∑ b:ZMod p, (ZMod.stdAddChar.mulShift (n:ZMod p)) b := by
       exact Finset.sum_congr rfl (fun b hb=>(hshift b).symm)
   _ = if p∣n then (p:ℂ) else 0 := by
     split_ifs with h
     · have hz:(n:ZMod p)=0 := hmod.mpr h
       simp [hz,AddChar.mulShift_apply,ZMod.card]
     · have hz:(n:ZMod p)≠0 := mt hmod.mp h
       exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hz)

/-- All-prime p untruncated U_p Hecke relation at eigenvalue zero.
    Valid for any c with the exact p-Euler recurrence, not a
    fictitious truncated polynomial. -/
theorem exact_inert_hecke_full_infinite_qseries (p:ℕ) [NeZero p] (hp:0<p)
  (c:ℕ→ℂ) (q:ℂ)
  (hrec:∀ k:ℕ, (p:ℂ)*c (p*k) = if p∣k then -(c (k/p)) else 0)
  (hsum:∀ b:ZMod p, Summable (fun n:ℕ=> c n*(q*ZMod.stdAddChar b)^n)) :
  (∑ b:ZMod p, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) +
       (∑' n:ℕ, c n*(q^(p*p))^n) = 0 := by
  have hmain :
    (∑ b:ZMod p, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) =
      -(∑' n:ℕ, c n*(q^(p*p))^n) := by
    calc
      (∑ b:ZMod p, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) =
         ∑' n:ℕ, ∑ b:ZMod p, c n*(q*ZMod.stdAddChar b)^n := by
           rw [Summable.tsum_finsetSum]
           intro b hb
           exact hsum b
      _ = ∑' n:ℕ, (c n*q^n)*(∑ b:ZMod p, (ZMod.stdAddChar b)^n) := by
          apply tsum_congr
          intro n
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          rw [mul_pow]
          ring
      _ = ∑' n:ℕ, if p∣n then (p:ℂ)*c n*q^n else 0 := by
          apply tsum_congr
          intro n
          rw [exact_pth_roots_filter]
          split_ifs <;> ring
      _ = ∑' k:ℕ, (p:ℂ)*c (p*k)*q^(p*k) := by
          rw [tsum_dvd_filter p hp]
      _ = ∑' k:ℕ, if p∣k then (-(c (k/p)))*q^(p*k) else 0 := by
          apply tsum_congr
          intro k
          rw [hrec k]
          split_ifs <;> ring
      _ = ∑' m:ℕ, (-c m)*q^((p*p)*m) := by
          rw [tsum_dvd_filter p hp]
          apply tsum_congr
          intro m
          simp only [Nat.mul_div_cancel_left _ hp]
          ring
      _ = -(∑' n:ℕ, c n*(q^(p*p))^n) := by
          rw [←tsum_neg]
          apply tsum_congr
          intro n
          rw [pow_mul]
          ring
  rw [hmain]
  simp

#print axioms exact_pth_roots_filter
#print axioms exact_inert_hecke_full_infinite_qseries
end GPT6OvernightUniversalHecke
