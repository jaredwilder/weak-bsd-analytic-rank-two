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

#print axioms deltaCochain_mem_ker
#print axioms deltaCochain_cocycle
#print axioms deltaCochain_section_change
#print axioms deltaCochain_add
#print axioms deltaCochain_of_invariant_lift
