import Tunnell80755Core
import Mathlib
/-!
Semantic check for exact Tunnell weighted counting algorithm.
Every weighted square-root term is the exact CARDINALITY of the
signed-integer solution cell, with zero signed once and nonzero twice.
Every member of the resulting finite triple set satisfies the ACTUAL
ternary Diophantine equation over Z, not a proxy predicate.
No Waldspurger theorem, no numeric oracle.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def signedValues (m:ℕ) : Finset ℤ := {(m:ℤ), -(m:ℤ)}

theorem signedValues_card (m:ℕ) :
    (signedValues m).card = signWeight m := by
  by_cases hm : m=0
  · subst m
    norm_num [signedValues,signWeight]
  · have hne : (m:ℤ) ≠ -(m:ℤ) := by
      have hp : 0 < (m:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      omega
    simp [signedValues,signWeight,hm,hne]

theorem signedValues_sq (m:ℕ) (u:ℤ) (hu:u∈signedValues m) :
    u^2=(m:ℤ)^2 := by
  simp only [signedValues, Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with hu|hu
  · rw [hu]
  · rw [hu]
    ring

def signedTripleSet (x y z:ℕ) : Finset ((ℤ×ℤ)×ℤ) :=
  ((signedValues x).product (signedValues y)).product (signedValues z)

theorem signedTripleSet_card (x y z:ℕ) :
    (signedTripleSet x y z).card =
      signWeight x * signWeight y * signWeight z := by
  simp [signedTripleSet,Finset.card_product,signedValues_card]

/-- Every sign choice gives a valid signed integer triple in the
original quadratic form, provided its absolute-value square sum
equals n. -/
theorem signedTripleSet_sound
    (n c x y z:ℕ) (h:c*z*z+2*x*x+y*y=n)
    (p:(ℤ×ℤ)×ℤ) (hp:p∈signedTripleSet x y z) :
      2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ) := by
  rcases Finset.mem_product.mp hp with ⟨hxy,hz⟩
  rcases Finset.mem_product.mp hxy with ⟨hx,hy⟩
  have hx2 := signedValues_sq x p.1.1 hx
  have hy2 := signedValues_sq y p.1.2 hy
  have hz2 := signedValues_sq z p.2 hz
  rw [hx2,hy2,hz2]
  have hcast : ((c:ℤ)*(z:ℤ)*(z:ℤ) +
      (2:ℤ)*(x:ℤ)*(x:ℤ) +
      (y:ℤ)*(y:ℤ))=(n:ℤ) := by
    exact_mod_cast h
  nlinarith [hcast]

def tunnellSolutionCell (n c x z:ℕ) :
    Finset ((ℤ×ℤ)×ℤ) :=
  if h:c*z*z+2*x*x≤n then
    let d := n-(c*z*z+2*x*x)
    let y := Nat.sqrt d
    if y*y=d then signedTripleSet x y z else ∅
  else ∅

theorem tunnellSolutionCell_card (n c x z:ℕ) :
    (tunnellSolutionCell n c x z).card =
      (if h:c*z*z+2*x*x≤n then
        let d := n-(c*z*z+2*x*x)
        let y := Nat.sqrt d
        if y*y=d then signWeight x * signWeight z * signWeight y else 0
      else 0) := by
  by_cases h1 : c*z*z+2*x*x ≤ n
  · simp only [tunnellSolutionCell, dif_pos h1]
    by_cases h2 : (Nat.sqrt (n - (c*z*z+2*x*x))) *
        (Nat.sqrt (n - (c*z*z+2*x*x))) =
        n-(c*z*z+2*x*x)
    · simp [h2, signedTripleSet_card]
      ac_rfl
    · simp [h2]
  · simp [tunnellSolutionCell, dif_neg h1]

theorem tunnellRow_is_cardinality_sum (n c z:ℕ) :
    tunnellRow n c z =
      ∑ x ∈ Finset.range (Nat.sqrt (n/2)+1),
        (tunnellSolutionCell n c x z).card := by
  unfold tunnellRow
  apply Finset.sum_congr rfl
  intro x hx
  exact (tunnellSolutionCell_card n c x z).symm

theorem tunnellSolutionCell_sound
    (n c x z:ℕ) (p:(ℤ×ℤ)×ℤ)
    (hp:p∈tunnellSolutionCell n c x z) :
    2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ) := by
  by_cases h1 : c*z*z+2*x*x ≤ n
  · have hh := hp
    simp only [tunnellSolutionCell,dif_pos h1] at hh
    by_cases h2 : (Nat.sqrt (n - (c*z*z+2*x*x))) *
        (Nat.sqrt (n - (c*z*z+2*x*x))) =
        n-(c*z*z+2*x*x)
    · simp only [if_pos h2] at hh
      have hEq : c*z*z+2*x*x+
          (Nat.sqrt (n - (c*z*z+2*x*x))) *
        (Nat.sqrt (n - (c*z*z+2*x*x)))=n := by
        rw [h2]
        exact Nat.add_sub_of_le h1
      exact signedTripleSet_sound n c x
        (Nat.sqrt (n - (c*z*z+2*x*x))) z hEq p hh
    · simp only [if_neg h2] at hh
      simp at hh
  · have hh := hp
    simp [tunnellSolutionCell,dif_neg h1] at hh

#print axioms signedValues_card
#print axioms signedValues_sq
#print axioms signedTripleSet_card
#print axioms signedTripleSet_sound
#print axioms tunnellSolutionCell_card
#print axioms tunnellRow_is_cardinality_sum
#print axioms tunnellSolutionCell_sound
end GPT6GZKFullStrike
