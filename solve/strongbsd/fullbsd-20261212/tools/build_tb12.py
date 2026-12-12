"""TB12 (step 12 /thinkbigger): two routes, each the WHOLE fullBSD_Q proof.
I1 TB12_1: every plumbing wall inside the inertia block repaired by the real Mathlib names
   (root normalClosure_le_iff, inertia membership is definitional, explicit action types).
I2 TB12_2: I1 + hkey's transitivity step written out (Q' is a Galois translate of the
   decomposition prime: Ideal.exists_smul_eq_of_under_eq), so the kernel's wall moves onto the
   local-surjection line alone."""
import pathlib

HERE = pathlib.Path(__file__).parent
src = (HERE / "TB11_9_fullBSD_Q.lean").read_text(encoding="utf-8")

def sub(text, old, new, label):
    if label.startswith("hdr") and old not in text:
        return text
    assert old in text, label
    return text.replace(old, new, 1)

t1 = src
t1 = sub(t1, "-- TB11_9 idea 4: inertia membership by definition (change) instead of a missing lemma",
         "-- TB12_1 plumbing: real Mathlib names inside the inertia block", "hdr")
t1 = sub(t1, "(IntermediateField.normalClosure_le_iff).mpr", "(normalClosure_le_iff).mpr", "ncl")
t1 = sub(t1, "have := (Ideal.mem_inertia _ _ _).mp σ.2", "have := σ.2", "meminert")
t1 = sub(t1, "(Q.comap (MulSemiringAction.toRingHom _ _\n",
         "(Q.comap (MulSemiringAction.toRingHom (M ≃ₐ[ℚ] M) (NumberField.RingOfIntegers M)\n", "act")
(HERE / "TB12_1_fullBSD_Q.lean").write_text(t1, encoding="utf-8")

old_hkey = """                            obtain ⟨τ, s, k, hk, hρ, hsI⟩ :=
                              Field.absoluteGaloisGroup.exists_conj_local_inertia_mul vℓ M Q' hρI"""
new_hkey = """                            -- transitivity over ℓ: Q' = τ̄ • Q₀ with Q₀ the prime cut out by ℚ̄ ↪ ℚ̄_ℓ
                            obtain ⟨τbar, hτbar⟩ := Ideal.exists_smul_eq_of_under_eq
                              (G := M ≃ₐ[ℚ] M) Q Q'
                              (by rw [Ideal.under_def, Ideal.under_def]
                                  exact (Ideal.over_def Q (Ideal.span {(ℓ : ℤ)})).symm.trans
                                    (Ideal.over_def Q' (Ideal.span {(ℓ : ℤ)})))
                            -- the local group surjects onto the decomposition group of Q₀, its inertia
                            -- onto I(Q₀); conjugating by a lift of τ̄ gives ρ = τ φℓ(s) τ⁻¹ · k
                            obtain ⟨τ, s, k, hk, hρ, hsI⟩ :=
                              Field.absoluteGaloisGroup.exists_conj_local_inertia_mul vℓ M Q' hρI"""
t2 = sub(t1, "-- TB12_1 plumbing: real Mathlib names inside the inertia block",
         "-- TB12_2 hkey transitivity written out over TB12_1 plumbing", "hdr2")
t2 = sub(t2, old_hkey, new_hkey, "hkey")
(HERE / "TB12_2_fullBSD_Q.lean").write_text(t2, encoding="utf-8")
print("wrote TB12_1", len(t1.splitlines()), "TB12_2", len(t2.splitlines()))
