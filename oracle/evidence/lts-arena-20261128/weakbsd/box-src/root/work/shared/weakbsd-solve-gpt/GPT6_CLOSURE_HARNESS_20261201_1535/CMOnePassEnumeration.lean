import CMHistogramArray
import E2605FastOneDimAllCoefficients
import Mathlib
/-!
CERTIFIED COMPUTABLE GAUSSIAN COEFFICIENT BATCH ENGINE.

The integer lattice is enumerated with a concrete duplicate-free list,
not classical choice, and a single executable Array fold accumulates
ALL Fourier coefficients simultaneously. The enumeration is proved
mathematically identical to the true E13Cert.hcF Gaussian norm box.
The real elliptic E2605 twist identity is then applied in the kernel.
-/
namespace GPT6CMHistogram
open Finset FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Executable integer range [-m,m]. -/
def cmInts (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map (fun k : ℕ => (k:ℤ)-(m:ℤ))

theorem cmInts_mem (m : ℕ) (z : ℤ) :
    z ∈ cmInts m ↔ -(m:ℤ) ≤ z ∧ z ≤ m := by
  simp only [cmInts, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k,hk,hz⟩
    omega
  · intro hz
    refine ⟨(z+(m:ℤ)).toNat, ?_, ?_⟩
    · have hp : 0 ≤ z + (m:ℤ) := by omega
      have he := Int.toNat_of_nonneg hp
      omega
    · have hp : 0 ≤ z + (m:ℤ) := by omega
      have he := Int.toNat_of_nonneg hp
      omega

theorem cmInts_nodup (m : ℕ) : (cmInts m).Nodup := by
  unfold cmInts
  have hinj : Function.Injective (fun k : ℕ => (k:ℤ)-(m:ℤ)) := by
    intro a b h
    have he : (a:ℤ) = (b:ℤ) := by linarith
    exact_mod_cast he
  exact List.Nodup.map hinj List.nodup_range

/-- Executable lexically ordered Cartesian lattice enumeration. -/
def cmPairs (m : ℕ) : List (ℤ × ℤ) :=
  (cmInts m).product (cmInts m)

theorem cmPairs_nodup (m : ℕ) : (cmPairs m).Nodup := by
  exact List.Nodup.product (cmInts_nodup m) (cmInts_nodup m)

theorem cmPairs_exact_box (m : ℕ) :
    (cmPairs m).toFinset = cmBox m := by
  classical
  ext xy
  rcases xy with ⟨x,y⟩
  simp only [List.mem_toFinset]
  change (x,y) ∈ cmPairs m ↔ (x,y) ∈ cmBox m
  simp [cmPairs, cmBox, List.mem_product, cmInts_mem]

/-- A FULL 100000-entry CM histogram in ONE executable lattice pass. -/
def cmHistogramOnePass (K : ℕ) : Array ℤ :=
  cmHistogramArray K (cmPairs (Nat.sqrt K))

/-- Kernel correctness theorem for EVERY generated coefficient of a
batch, regardless of batch size. -/
theorem onePass_matches_hcF (K n : ℕ) (hn : n ≤ K) :
    (cmHistogramOnePass K).getD n 0 = E13Cert.hcF n (Nat.sqrt K) := by
  unfold cmHistogramOnePass
  exact histogram_array_matches_original_hcF K n hn
    (cmPairs (Nat.sqrt K)) (cmPairs_nodup (Nat.sqrt K))
    (cmPairs_exact_box (Nat.sqrt K))

/-- Existing E32 CM coefficient is exactly the ONE shared histogram's
entry n for 316≤n≤100000; no per-n lattice recomputation. -/
theorem hc_equals_onePass_hundred_thousand
    (n : ℕ) (hlo : 316 ≤ n) (hhi : n ≤ 100000) :
    hc n = (cmHistogramOnePass 100000).getD n 0 := by
  have hm : Nat.sqrt 100000 ≤ n := by
    have hs : Nat.sqrt 100000 = 316 := by decide +kernel
    omega
  have hb : n < (Nat.sqrt 100000+1)^2 := by
    have hs : Nat.sqrt 100000 = 316 := by decide +kernel
    rw [hs]
    omega
  rw [E13Cert.hc_eq_hcF n (Nat.sqrt 100000) hm hb]
  exact (onePass_matches_hcF 100000 n hhi).symm

/-- The actual E2605 Hasse--Weil L-function coefficient, not a proxy,
for n in the large 316..100000 block, from ONE shared computed array. -/
theorem actual_E2605_coefficient_from_one_histogram
    (n : ℕ) (hlo : 316 ≤ n) (hhi : n ≤ 100000) :
    (W 2605).LFunction n =
      (FearlessSquarefreeCoeff.χJ 2605) n *
        (cmHistogramOnePass 100000).getD n 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
    2605 (by decide) FearlessClose2605Final.squarefree_2605
    (by decide) n (by omega)
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [E32_LFunction_eq_hc, hc_equals_onePass_hundred_thousand n hlo hhi] at h
  exact h

#print axioms cmInts_mem
#print axioms cmInts_nodup
#print axioms cmPairs_exact_box
#print axioms onePass_matches_hcF
#print axioms actual_E2605_coefficient_from_one_histogram
end GPT6CMHistogram
