import Mathlib

/-! LCLat1 (615217b5, cowboy ride volley 7): THE RATIONAL SPAN OF A LATTICE.
`RatSpan Λ x`: a nonzero integer multiple of x lies in Λ. Closed under addition, rational multiples and (for a
conjugation-stable Λ) complex conjugation; a number whose plus part and minus part are rational multiples of
elements of the span lies in the span; and a homomorphism from a finitely generated group with values in the span
has ONE integer D ≠ 0 with D·(every value) in Λ.
Use: Λ = the period lattice of an elliptic curve over ℚ, the homomorphism = the Γ0(N) loop symbols of its newform. -/

namespace FullBSDQ.LCLat

open scoped ComplexConjugate

/-- `x` lies in the rational span of `Λ`. -/
def RatSpan (Λ : Submodule ℤ ℂ) (x : ℂ) : Prop := ∃ n : ℤ, n ≠ 0 ∧ (n : ℂ) * x ∈ Λ

theorem int_mul_mem (Λ : Submodule ℤ ℂ) (m : ℤ) {x : ℂ} (hx : x ∈ Λ) : (m : ℂ) * x ∈ Λ := by
  have h := Λ.smul_mem m hx
  rwa [zsmul_eq_mul] at h

theorem RatSpan.add {Λ : Submodule ℤ ℂ} {x y : ℂ} (hx : RatSpan Λ x) (hy : RatSpan Λ y) :
    RatSpan Λ (x + y) := by
  obtain ⟨n, hn, hnx⟩ := hx
  obtain ⟨m, hm, hmy⟩ := hy
  refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
  have h1 := int_mul_mem Λ m hnx
  have h2 := int_mul_mem Λ n hmy
  have e : ((n * m : ℤ) : ℂ) * (x + y) = (m : ℂ) * ((n : ℂ) * x) + (n : ℂ) * ((m : ℂ) * y) := by
    push_cast
    ring
  rw [e]
  exact Λ.add_mem h1 h2

theorem RatSpan.rat_mul {Λ : Submodule ℤ ℂ} (q : ℚ) {x : ℂ} (hx : RatSpan Λ x) :
    RatSpan Λ ((q : ℂ) * x) := by
  obtain ⟨n, hn, hnx⟩ := hx
  refine ⟨n * (q.den : ℤ), mul_ne_zero hn (by exact_mod_cast q.den_nz), ?_⟩
  have h1 := int_mul_mem Λ q.num hnx
  have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num q
  have e : ((n * (q.den : ℤ) : ℤ) : ℂ) * ((q : ℂ) * x) = (q.num : ℂ) * ((n : ℂ) * x) := by
    push_cast
    linear_combination (n : ℂ) * x * hq
  rw [e]
  exact h1

theorem RatSpan.conj {Λ : Submodule ℤ ℂ} (hΛ : ∀ z : ℂ, conj z ∈ Λ ↔ z ∈ Λ) {x : ℂ}
    (hx : RatSpan Λ x) : RatSpan Λ (conj x) := by
  obtain ⟨n, hn, hnx⟩ := hx
  refine ⟨n, hn, ?_⟩
  have h := (hΛ _).mpr hnx
  rwa [map_mul, map_intCast] at h

theorem ratSpan_of_rat_mul_mem {Λ : Submodule ℤ ℂ} (d : ℚ) (hd : d ≠ 0) {x : ℂ}
    (h : (d : ℂ) * x ∈ Λ) : RatSpan Λ x := by
  refine ⟨d.num, Rat.num_ne_zero.mpr hd, ?_⟩
  have h1 := int_mul_mem Λ (d.den : ℤ) h
  have hq : (d : ℂ) * (d.den : ℂ) = (d.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num d
  have e : (d.num : ℂ) * x = (((d.den : ℤ)) : ℂ) * ((d : ℂ) * x) := by
    push_cast
    linear_combination (-x) * hq
  rw [e]
  exact h1

/-- A number whose plus part and minus part are rational multiples of the plus and minus parts of elements of the
rational span lies in the rational span. -/
theorem ratSpan_of_plus_minus {Λ : Submodule ℤ ℂ} (hΛ : ∀ z : ℂ, conj z ∈ Λ ↔ z ∈ Λ) (z v v' : ℂ)
    (R R' : ℚ) (hv : RatSpan Λ v) (hv' : RatSpan Λ v')
    (hp : z + conj z = (R : ℂ) * (v + conj v)) (hm : z - conj z = (R' : ℂ) * (v' - conj v')) :
    RatSpan Λ z := by
  have h1 : RatSpan Λ ((R : ℂ) * (v + conj v)) := (hv.add (hv.conj hΛ)).rat_mul R
  have hneg : RatSpan Λ (-(conj v')) := by
    have h := (hv'.conj hΛ).rat_mul (-1)
    have e : (((-1 : ℚ)) : ℂ) * conj v' = -(conj v') := by
      push_cast
      ring
    rwa [e] at h
  have h2 : RatSpan Λ ((R' : ℂ) * (v' - conj v')) := by
    rw [sub_eq_add_neg]
    exact (hv'.add hneg).rat_mul R'
  have h3 := (h1.add h2).rat_mul (1 / 2)
  have e : z = (((1 / 2 : ℚ)) : ℂ) * ((R : ℂ) * (v + conj v) + (R' : ℂ) * (v' - conj v')) := by
    rw [← hp, ← hm]
    push_cast
    ring
  rw [e]
  exact h3

/-- One integer for a finite set of generators, hence for the subgroup they generate. -/
theorem ratSpan_common_closure {G : Type*} [Group G] (φ : G →* Multiplicative ℂ) (Λ : Submodule ℤ ℂ)
    (S : Set G) (hS : S.Finite) (h : ∀ s ∈ S, RatSpan Λ (Multiplicative.toAdd (φ s))) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ g ∈ Subgroup.closure S, (D : ℂ) * Multiplicative.toAdd (φ g) ∈ Λ := by
  have hfin : ∃ D : ℤ, D ≠ 0 ∧ ∀ s ∈ S, (D : ℂ) * Multiplicative.toAdd (φ s) ∈ Λ := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun s hs => absurd hs (Set.notMem_empty s)⟩
    | @insert x T hx hT ih =>
      obtain ⟨D, hD, hDT⟩ := ih (fun s hs => h s (Set.mem_insert_of_mem x hs))
      obtain ⟨n, hn, hnx⟩ := h x (Set.mem_insert x T)
      refine ⟨D * n, mul_ne_zero hD hn, fun s hs => ?_⟩
      rcases Set.mem_insert_iff.mp hs with hsx | hsT
      · have h1 := int_mul_mem Λ D hnx
        have e : ((D * n : ℤ) : ℂ) * Multiplicative.toAdd (φ s) =
            (D : ℂ) * ((n : ℂ) * Multiplicative.toAdd (φ x)) := by
          rw [hsx]
          push_cast
          ring
        rw [e]
        exact h1
      · have h1 := int_mul_mem Λ n (hDT s hsT)
        have e : ((D * n : ℤ) : ℂ) * Multiplicative.toAdd (φ s) =
            (n : ℂ) * ((D : ℂ) * Multiplicative.toAdd (φ s)) := by
          push_cast
          ring
        rw [e]
        exact h1
  obtain ⟨D, hD, hDS⟩ := hfin
  refine ⟨D, hD, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hDS x hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, toAdd_mul, mul_add]
    exact Λ.add_mem hx hy
  | inv x _ hx =>
    rw [map_inv, toAdd_inv, mul_neg]
    exact Λ.neg_mem hx

/-- For a finitely generated group: ONE integer D ≠ 0 with D·(every value) in Λ. -/
theorem ratSpan_common_fg {G : Type*} [Group G] [Group.FG G] (φ : G →* Multiplicative ℂ)
    (Λ : Submodule ℤ ℂ) (h : ∀ g : G, RatSpan Λ (Multiplicative.toAdd (φ g))) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ g : G, (D : ℂ) * Multiplicative.toAdd (φ g) ∈ Λ := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨D, hD, hall⟩ := ratSpan_common_closure φ Λ S hfin (fun s _ => h s)
  exact ⟨D, hD, fun g => hall g (by rw [hS]; exact Subgroup.mem_top g)⟩

end FullBSDQ.LCLat

#print axioms FullBSDQ.LCLat.ratSpan_of_plus_minus
#print axioms FullBSDQ.LCLat.ratSpan_common_fg
