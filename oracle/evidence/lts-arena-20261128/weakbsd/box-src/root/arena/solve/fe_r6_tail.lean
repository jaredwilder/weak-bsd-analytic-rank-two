
/- /kbk process r6: THE FAMILY KERNEL, explicit for every n ≡ 5 mod 8. Residues mod N = 4n on the normalized
classes (X odd, Y even, X + Y ≡ 1 mod 4), weight χ_n(X² + Y²) (Jacobi symbol). The ε = -1 self-dual FE is proved
from blockF_FE; OPEN only at the two q-series identities, now stated for THIS explicit kernel. -/
def normdN (X Y : ℤ) : Prop := X % 2 = 1 ∧ Y % 2 = 0 ∧ (X + Y) % 4 = 1
instance (X Y : ℤ) : Decidable (normdN X Y) := by unfold normdN; infer_instance

/-- the explicit family kernel data: residue set and χ_n weights mod 4n. -/
noncomputable def famS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) (4 * n) ×ˢ Finset.Ico (0 : ℤ) (4 * n)).filter (fun i => normdN i.1 i.2)

def famW (n : ℕ) (i : ℤ × ℤ) : ℤ := if normdN i.1 i.2 then jacobiSym (i.1 ^ 2 + i.2 ^ 2) n else 0

/-- GAP Q (per n, explicit): the two q-series identities for famS/famW at modulus 4n, scale M = 2(4n)² = 32n². -/
theorem fam_qseries (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (A : ℂ) (a : ℕ → ℤ),
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
        A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) ∧
      (∀ x : ℝ, 0 < x → blockG (famS n) (famW n) (4 * n) x =
        -((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) := by
  obtain ⟨hp, h8⟩ := hn
  have hN : 0 < 4 * n := by have := hp.pos; omega
  -- F side: the weighted lattice theta (CLEAN, blockF_lattice); collecting X² + Y² = k gives a k.
  have hlat := fun x (hx : (0 : ℝ) < x) => blockF_lattice (famS n) (famW n) (4 * n) hN hx
  sorry

/-- **THE FAMILY SELF-DUAL KERNEL**: every n ≡ 5 mod 8 (prime) has an explicit ε = -1 CM kernel. OPEN at fam_qseries. -/
theorem fam_kernel_FE (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) * x) := by
  obtain ⟨A, a, hF, hG⟩ := fam_qseries n hn
  exact blockF_FE (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2) A a hF hG hx

#print axioms fam_kernel_FE
