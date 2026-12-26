import Mathlib

/-! Pseudo-isomorphism invariance of the Euler characteristic: for 0 -> M -> N -> C -> 0 with C finite and
compatible endomorphisms T, #ker T_M * #coker T_N = #ker T_N * #coker T_M. Built on Mathlib's module snake
lemma (connecting map delta, exact at both of its ends) plus the outer exactness and the six-term count.
This is what lets the coinvariant sizes of I71/I72 (elementary Lambda-modules) apply to a Selmer group
that is only pseudo-isomorphic to one. -/

open Function LinearMap

section Count
variable {X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
  [AddCommGroup X₄] [AddCommGroup X₅] [AddCommGroup X₆]

theorem card_ker_mul_range' {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →ₗ[ℤ] B) : Nat.card A = Nat.card (ker f) * Nat.card (range f) := by
  rw [Submodule.card_eq_card_quotient_mul_card (ker f), Nat.card_congr f.quotKerEquivRange.toEquiv]

theorem six_term_card_lin (f₁ : X₁ →ₗ[ℤ] X₂) (f₂ : X₂ →ₗ[ℤ] X₃) (f₃ : X₃ →ₗ[ℤ] X₄)
    (f₄ : X₄ →ₗ[ℤ] X₅) (f₅ : X₅ →ₗ[ℤ] X₆)
    (h₁ : Injective f₁) (e₂ : Exact f₁ f₂) (e₃ : Exact f₂ f₃) (e₄ : Exact f₃ f₄) (e₅ : Exact f₄ f₅)
    (h₆ : Surjective f₅) [Finite X₂] [Finite X₃] [Finite X₄] [Finite X₅] :
    Nat.card X₁ * Nat.card X₃ * Nat.card X₅ = Nat.card X₂ * Nat.card X₄ * Nat.card X₆ := by
  have c1 : Nat.card X₁ = Nat.card (range f₁) :=
    Nat.card_congr (LinearEquiv.ofInjective f₁ h₁).toEquiv
  have c2 := card_ker_mul_range' f₂
  have c3 := card_ker_mul_range' f₃
  have c4 := card_ker_mul_range' f₄
  have c5 := card_ker_mul_range' f₅
  have c6 : Nat.card X₆ = Nat.card (range f₅) := by
    rw [LinearMap.range_eq_top.mpr h₆]
    exact (Nat.card_congr (Submodule.topEquiv).toEquiv).symm
  rw [LinearMap.exact_iff.mp e₂] at c2
  rw [LinearMap.exact_iff.mp e₃] at c3
  rw [LinearMap.exact_iff.mp e₄] at c4
  rw [LinearMap.exact_iff.mp e₅] at c5
  rw [c1, c2, c3, c4, c5, c6]
  ring

theorem coker_card_eq_ker_card' {C : Type*} [AddCommGroup C] [Finite C] (t : C →ₗ[ℤ] C) :
    Nat.card (C ⧸ range t) = Nat.card (ker t) := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (range t)
  have h2 := Submodule.card_eq_card_quotient_mul_card (ker t)
  rw [Nat.card_congr t.quotKerEquivRange.toEquiv] at h2
  have hpos : 0 < Nat.card (range t) := Nat.card_pos
  have e : Nat.card (C ⧸ range t) * Nat.card (range t) = Nat.card (ker t) * Nat.card (range t) := by
    rw [mul_comm, ← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos e

end Count

section Euler
variable {M N C : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup C]

theorem snake_six (i : M →ₗ[ℤ] N) (π : N →ₗ[ℤ] C) (hex : Exact i π) (hi : Injective i)
    (hπ : Surjective π) (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N) (tC : C →ₗ[ℤ] C)
    (h₁ : i ∘ₗ tM = tN ∘ₗ i) (h₂ : π ∘ₗ tN = tC ∘ₗ π)
    [Finite (ker tN)] [Finite (ker tC)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (ker tC) * Nat.card (N ⧸ range tN) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (C ⧸ range tC) := by
  have H₁ : ∀ m, i (tM m) = tN (i m) := fun m => LinearMap.congr_fun h₁ m
  have H₂ : ∀ n, π (tN n) = tC (π n) := fun n => LinearMap.congr_fun h₂ n
  let k₁ : ker tM →ₗ[ℤ] ker tN := i.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢; rw [← H₁, hx, map_zero])
  let k₂ : ker tN →ₗ[ℤ] ker tC := π.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢; rw [← H₂, hx, map_zero])
  let q₁ : (M ⧸ range tM) →ₗ[ℤ] (N ⧸ range tN) := (range tM).mapQ (range tN) i (by
    rintro _ ⟨m, rfl⟩; exact ⟨i m, (H₁ m).symm⟩)
  let q₂ : (N ⧸ range tN) →ₗ[ℤ] (C ⧸ range tC) := (range tN).mapQ (range tC) π (by
    rintro _ ⟨n, rfl⟩; exact ⟨π n, (H₂ n).symm⟩)
  let δ := SnakeLemma.δ' (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i) (f₂ := π) (hf := hex)
    (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂) (ι₃ := (ker tC).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) hπ hi
  have eδr : Exact k₂ δ := SnakeLemma.exact_δ'_right (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i)
    (f₂ := π) (hf := hex) (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂)
    (ι₂ := (ker tN).subtype) (hι₂ := LinearMap.exact_subtype_ker_map tN) (ι₃ := (ker tC).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) hπ hi k₂ (LinearMap.ext fun _ => rfl)
    (Submodule.injective_subtype _)
  have eδl : Exact δ q₁ := SnakeLemma.exact_δ'_left (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i)
    (f₂ := π) (hf := hex) (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂)
    (ι₃ := (ker tC).subtype) (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) (π₂ := (range tN).mkQ)
    (hπ₂ := LinearMap.exact_map_mkQ_range tN) hπ hi q₁ (LinearMap.ext fun _ => rfl)
    (Submodule.mkQ_surjective _)
  have ik₁ : Injective k₁ := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  have e₁₂ : Exact k₁ k₂ := by
    intro y
    constructor
    · intro h
      have hy : π y.1 = 0 := congrArg Subtype.val h
      obtain ⟨m, hm⟩ := (hex y.1).mp hy
      have hm0 : tM m = 0 := by
        apply hi
        rw [H₁, hm, map_zero]
        exact y.2
      exact ⟨⟨m, hm0⟩, Subtype.ext hm⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((hex _).mpr ⟨x.1, rfl⟩)
  have e₄₅ : Exact q₁ q₂ := by
    intro y
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have h' : π n ∈ range tC := (Submodule.Quotient.mk_eq_zero _).mp h
      obtain ⟨c, hc⟩ := h'
      obtain ⟨n', rfl⟩ := hπ c
      have hz : π (n - tN n') = 0 := by rw [map_sub, H₂, hc, sub_self]
      obtain ⟨m, hm⟩ := (hex _).mp hz
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      change Submodule.Quotient.mk (i m) = Submodule.Quotient.mk n
      rw [Submodule.Quotient.eq, hm]
      exact ⟨-n', by rw [map_neg]; abel⟩
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← hx]
      change Submodule.Quotient.mk (π (i m)) = 0
      rw [(hex _).mpr ⟨m, rfl⟩]
      rfl
  have sq₂ : Surjective q₂ := by
    intro y
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨n, rfl⟩ := hπ c
    exact ⟨Submodule.Quotient.mk n, rfl⟩
  exact six_term_card_lin k₁ k₂ δ q₁ q₂ ik₁ e₁₂ eδr eδl e₄₅ sq₂

end Euler

section Euler2
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- **invariance under a surjection with finite kernel**: for 0 -> A -> M -> N -> 0 with A finite and
compatible T, #ker T_M * #coker T_N = #ker T_N * #coker T_M. -/
theorem euler_char_invariance_quot {A : Type*} [AddCommGroup A] (i : A →ₗ[ℤ] M) (π : M →ₗ[ℤ] N)
    (hex : Exact i π) (hi : Injective i) (hπ : Surjective π) (tA : A →ₗ[ℤ] A) (tM : M →ₗ[ℤ] M)
    (tN : N →ₗ[ℤ] N) (h₁ : i ∘ₗ tA = tM ∘ₗ i) (h₂ : π ∘ₗ tM = tN ∘ₗ π) [Finite A]
    [Finite (ker tM)] [Finite (ker tN)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (N ⧸ range tN) = Nat.card (ker tN) * Nat.card (M ⧸ range tM) := by
  haveI : Finite (A ⧸ range tA) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have key := snake_six i π hex hi hπ tA tM tN h₁ h₂
  rw [← coker_card_eq_ker_card' tA] at key
  have hpos : 0 < Nat.card (A ⧸ range tA) := Nat.card_pos
  have e : Nat.card (ker tM) * Nat.card (N ⧸ range tN) * Nat.card (A ⧸ range tA) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (A ⧸ range tA) := by
    linarith [key]
  exact Nat.eq_of_mul_eq_mul_right hpos e


/-- **invariance under an injection with finite cokernel** (from snake_six). -/
theorem euler_char_invariance_sub {C : Type*} [AddCommGroup C] (i : M →ₗ[ℤ] N) (π : N →ₗ[ℤ] C)
    (hex : Exact i π) (hi : Injective i) (hπ : Surjective π) (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N)
    (tC : C →ₗ[ℤ] C) (h₁ : i ∘ₗ tM = tN ∘ₗ i) (h₂ : π ∘ₗ tN = tC ∘ₗ π) [Finite C]
    [Finite (ker tN)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (N ⧸ range tN) = Nat.card (ker tN) * Nat.card (M ⧸ range tM) := by
  have key := snake_six i π hex hi hπ tM tN tC h₁ h₂
  rw [coker_card_eq_ker_card' tC] at key
  have hpos : 0 < Nat.card (ker tC) := Nat.card_pos
  have e : Nat.card (ker tM) * Nat.card (N ⧸ range tN) * Nat.card (ker tC) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (ker tC) := by linarith [key]
  exact Nat.eq_of_mul_eq_mul_right hpos e

end Euler2

section Chain
variable {M N S E : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup S] [AddCommGroup E]

/-- **the Euler chain**: M ->> N (finite kernel) >-> S <-< E (finite cokernels), T compatible, T injective
on E with #coker T_E = c: then #coker T_M = #ker T_M * c. -/
theorem euler_chain (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N) (tS : S →ₗ[ℤ] S) (tE : E →ₗ[ℤ] E)
    (f : M →ₗ[ℤ] N) (hf : Surjective f) (hfT : f ∘ₗ tM = tN ∘ₗ f) [Finite (ker f)]
    (g : N →ₗ[ℤ] S) (hg : Injective g) (hgT : g ∘ₗ tN = tS ∘ₗ g) [Finite (S ⧸ range g)]
    (h : E →ₗ[ℤ] S) (hh : Injective h) (hhT : h ∘ₗ tE = tS ∘ₗ h) [Finite (S ⧸ range h)]
    [Finite (ker tM)] [Finite (ker tN)] [Finite (ker tS)]
    [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] [Finite (S ⧸ range tS)] [Finite (E ⧸ range tE)]
    (hE0 : ker tE = ⊥) (c : ℕ) (hEc : Nat.card (E ⧸ range tE) = c) :
    Nat.card (M ⧸ range tM) = Nat.card (ker tM) * c := by
  haveI : Finite (ker tE) := by rw [hE0]; infer_instance
  have hkE : Nat.card (ker tE) = 1 := by rw [hE0]; simp
  -- (3) E into S
  let tCE := (range h).mapQ (range h) tS (by rintro _ ⟨x, rfl⟩; exact ⟨tE x, LinearMap.congr_fun hhT x⟩)
  have e3 := euler_char_invariance_sub h (range h).mkQ (LinearMap.exact_map_mkQ_range h) hh
    (Submodule.mkQ_surjective _) tE tS tCE hhT (LinearMap.ext fun _ => rfl)
  rw [hkE, one_mul, hEc] at e3
  -- (2) N into S
  let tCN := (range g).mapQ (range g) tS (by rintro _ ⟨x, rfl⟩; exact ⟨tN x, LinearMap.congr_fun hgT x⟩)
  have e2 := euler_char_invariance_sub g (range g).mkQ (LinearMap.exact_map_mkQ_range g) hg
    (Submodule.mkQ_surjective _) tN tS tCN hgT (LinearMap.ext fun _ => rfl)
  have hkS : 0 < Nat.card (ker tS) := Nat.card_pos
  have hN : Nat.card (N ⧸ range tN) = Nat.card (ker tN) * c := by
    rw [e3] at e2
    have : Nat.card (N ⧸ range tN) * Nat.card (ker tS) = Nat.card (ker tN) * c * Nat.card (ker tS) := by
      linarith [e2]
    exact Nat.eq_of_mul_eq_mul_right hkS this
  -- (1) M onto N
  let tA : ker f →ₗ[ℤ] ker f := tM.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢
    have := LinearMap.congr_fun hfT x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero])
  have e1 := euler_char_invariance_quot (ker f).subtype f (LinearMap.exact_subtype_ker_map f)
    (Submodule.injective_subtype _) hf tA tM tN (LinearMap.ext fun _ => rfl) hfT
  have hkN : 0 < Nat.card (ker tN) := Nat.card_pos
  rw [hN] at e1
  have : Nat.card (M ⧸ range tM) * Nat.card (ker tN) = Nat.card (ker tM) * c * Nat.card (ker tN) := by
    linarith [e1]
  exact Nat.eq_of_mul_eq_mul_right hkN this

end Chain

#print axioms euler_char_invariance_sub
#print axioms euler_chain
