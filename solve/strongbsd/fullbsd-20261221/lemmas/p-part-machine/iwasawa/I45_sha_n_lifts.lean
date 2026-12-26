-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

variable {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]

/-- **n-torsion classes of H^1(G, B) lift to H^1(G, B[n])** (B n-divisible, s a section of [n]):
if f is a crossed homomorphism with n f = the coboundary of b, then
f' sigma = f sigma - (sigma s(b) - s(b)) is a crossed homomorphism with values in B[n], and f - f' is a
coboundary, so f' has the same class as f in H^1(G, B). This is surjectivity of Sel_n -> Sha[n]. -/
theorem lift_torsion_class (n : ℕ) (s : B → B) (hs : ∀ b, n • s b = b) (f : G → B)
    (hf : ∀ σ τ : G, f (σ * τ) = σ • f τ + f σ) (b : B) (hb : ∀ σ : G, n • f σ = σ • b - b) :
    (∀ σ : G, n • (f σ - (σ • s b - s b)) = 0) ∧
      (∀ σ τ : G, (f (σ * τ) - ((σ * τ) • s b - s b)) =
        σ • (f τ - (τ • s b - s b)) + (f σ - (σ • s b - s b))) ∧
      (∀ σ : G, f σ - (f σ - (σ • s b - s b)) = σ • s b - s b) := by
  refine ⟨fun σ => ?_, fun σ τ => ?_, fun σ => by abel⟩
  · rw [smul_sub, hb σ, smul_sub, ← smul_comm σ n (s b), hs]
    abel
  · rw [hf σ τ, mul_smul]
    simp only [smul_sub]
    abel

/-- kernel of Sel_n -> Sha[n] is the image of B^G / n: an E[n]-valued crossed homomorphism g that is
the B-coboundary of b equals the Kummer cocycle of the invariant point c = n b (section value b). -/
theorem kernel_is_kummer (n : ℕ) (g : G → B) (hgn : ∀ σ : G, n • g σ = 0) (b : B)
    (hgb : ∀ σ : G, g σ = σ • b - b) :
    (∀ σ : G, σ • (n • b) = n • b) ∧ ∀ σ : G, g σ = σ • b - b := by
  refine ⟨fun σ => ?_, hgb⟩
  have h := hgn σ
  rw [hgb σ, smul_sub, smul_comm n σ b] at h
  exact sub_eq_zero.mp h

#print axioms lift_torsion_class
#print axioms kernel_is_kummer
