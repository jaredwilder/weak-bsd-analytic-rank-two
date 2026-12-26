-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

variable {G B C : Type*} [Group G] [AddCommGroup B] [AddCommGroup C]
  [DistribMulAction G B] [DistribMulAction G C]

/-- the connecting cochain: for a section s of pi and c in C, delta c (sigma) = sigma s(c) - s(c). -/
def deltaCochain (s : C → B) (c : C) (σ : G) : B := σ • s c - s c

/-- for G-invariant c and an equivariant pi with pi o s = id, delta c lands in ker pi. -/
theorem deltaCochain_mem_ker (π : B →+ C) (hπ : ∀ (σ : G) (b : B), π (σ • b) = σ • π b)
    (s : C → B) (hs : ∀ c, π (s c) = c) (c : C) (hc : ∀ σ : G, σ • c = c) (σ : G) :
    π (deltaCochain s c σ) = 0 := by
  rw [deltaCochain, map_sub, hπ, hs, hc, sub_self]

/-- delta c is a crossed homomorphism (1-cocycle): delta(sigma tau) = sigma delta(tau) + delta(sigma). -/
theorem deltaCochain_cocycle (s : C → B) (c : C) (σ τ : G) :
    deltaCochain s c (σ * τ) = σ • deltaCochain s c τ + deltaCochain s c σ := by
  simp only [deltaCochain, mul_smul, smul_sub]
  abel

/-- changing the section changes delta c by a coboundary: delta' - delta = sigma b - b with b = s' c - s c. -/
theorem deltaCochain_section_change (s s' : C → B) (c : C) (σ : G) :
    deltaCochain s' c σ - deltaCochain s c σ = σ • (s' c - s c) - (s' c - s c) := by
  simp only [deltaCochain, smul_sub]
  abel

/-- delta is additive in c up to a coboundary: delta(c + c') - delta c - delta c' = sigma b - b,
b = s(c + c') - s c - s c'. -/
theorem deltaCochain_add (s : C → B) (c c' : C) (σ : G) :
    deltaCochain s (c + c') σ - deltaCochain s c σ - deltaCochain s c' σ =
      σ • (s (c + c') - s c - s c') - (s (c + c') - s c - s c') := by
  simp only [deltaCochain, smul_sub]
  abel

/-- exactness at C^G: if c is the image of a G-invariant b, delta c is a coboundary (zero class). -/
theorem deltaCochain_of_invariant_lift (s : C → B) (π : B →+ C) (b : B) (hb : ∀ σ : G, σ • b = b)
    (c : C) (hcb : π b = c) (σ : G) :
    deltaCochain s c σ = -(σ • (b - s c) - (b - s c)) := by
  simp only [deltaCochain, smul_sub, hb]
  abel


/-- exactness at C^G, converse: if delta c is the coboundary of a (in A = ker pi, inside B), then
b = s c - a is a G-invariant lift of c. -/
theorem lift_of_delta_coboundary (π : B →+ C) (s : C → B) (hs : ∀ c, π (s c) = c) (c : C) (a : B)
    (ha : π a = 0) (hδ : ∀ σ : G, deltaCochain s c σ = σ • a - a) :
    (∀ σ : G, σ • (s c - a) = s c - a) ∧ π (s c - a) = c := by
  refine ⟨fun σ => ?_, by rw [map_sub, hs, ha, sub_zero]⟩
  have h := hδ σ
  simp only [deltaCochain] at h
  rw [smul_sub]
  linear_combination (norm := abel) h

/-- exactness at H^1(G,A), one way: delta c becomes a coboundary in B (of s c). -/
theorem delta_coboundary_in_B (s : C → B) (c : C) (σ : G) :
    deltaCochain s c σ = σ • s c - s c := rfl

/-- exactness at H^1(G,A), other way: an A-valued cocycle f that is the B-coboundary of b equals
delta (pi b) up to the coboundary of s(pi b) - b, which lies in A = ker pi; and pi b is G-invariant. -/
theorem cocycle_eq_delta_of_B_coboundary (π : B →+ C) (hπ : ∀ (σ : G) (b : B), π (σ • b) = σ • π b)
    (s : C → B) (hs : ∀ c, π (s c) = c) (f : G → B) (hfA : ∀ σ, π (f σ) = 0) (b : B)
    (hfb : ∀ σ : G, f σ = σ • b - b) :
    (∀ σ : G, σ • π b = π b) ∧ π (s (π b) - b) = 0 ∧
      ∀ σ : G, deltaCochain s (π b) σ - f σ = σ • (s (π b) - b) - (s (π b) - b) := by
  refine ⟨fun σ => ?_, by rw [map_sub, hs, sub_self], fun σ => ?_⟩
  · have h := hfA σ
    rw [hfb σ, map_sub, hπ] at h
    exact sub_eq_zero.mp h
  · rw [deltaCochain, hfb σ, smul_sub]
    abel


/-- multiplication by n as an equivariant additive map. -/
def mulN (E : Type*) [AddCommGroup E] (n : ℕ) : E →+ E := nsmulAddMonoidHom n

/-- the Kummer map is injective on E(K)/n: for an n-divisible G-module E (section s of [n]) and a
G-invariant point c, delta c is the coboundary of an n-torsion point iff c = n b for a G-invariant b. -/
theorem kummer_injective {E : Type*} [AddCommGroup E] [DistribMulAction G E] (n : ℕ)
    (s : E → E) (hs : ∀ c, n • s c = c) (c : E) (hc : ∀ σ : G, σ • c = c) :
    (∃ a : E, n • a = 0 ∧ ∀ σ : G, deltaCochain s c σ = σ • a - a) ↔
      ∃ b : E, (∀ σ : G, σ • b = b) ∧ n • b = c := by
  constructor
  · rintro ⟨a, ha, hδ⟩
    obtain ⟨hinv, hlift⟩ := lift_of_delta_coboundary (mulN E n) s hs c a ha hδ
    exact ⟨s c - a, hinv, hlift⟩
  · rintro ⟨b, hb, hbc⟩
    refine ⟨s c - b, ?_, fun σ => ?_⟩
    · rw [smul_sub, hs, hbc, sub_self]
    · rw [deltaCochain, smul_sub, hb]
      abel

#print axioms kummer_injective
