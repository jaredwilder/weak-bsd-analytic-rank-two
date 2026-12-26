"""mk_spec42.py - LC42a spec (Gemini answer, route 3, the duality-free half): THE REGULATOR UNDER AN ISOGENY.

Base LC41c. Adds, in the file's Heights section (variable E):
  LC_mem_torsion_of_finAddOrder        an element of finite order lies in the torsion submodule
  LC_torsion_of_canonicalHeight_zero   canonical height zero => torsion (Northcott on the multiples of the point)
  LC_regulator_of_height_scaling       for ANY homomorphism phi : E(Q) -> E'(Q) with h'(phi P) = d * h(P), d != 0,
                                       between curves of equal rank r:
                                           d^r * Reg(E) = n^2 * Reg(E')    for a natural number n > 0
                                       (n is the index of phi(E(Q)) in E'(Q) modulo torsion).
An isogeny of degree d scales canonical heights by d; that fact is a hypothesis here, it is not proved in this file.
usage: python -u LC/mk_spec42.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ANCHOR = "/-- Rank one: every non-torsion point has ⟨z, z⟩ = n² · Reg with n = [E(ℚ)/tors : ℤ z] > 0. -/"
RK = "Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)"
RK2 = "Module.finrank ℤ (E'.Point ⧸ Submodule.torsion ℤ E'.Point)"

THM = (
    "/-- LC42 (615217b5): an element of finite order lies in the torsion submodule. -/\n"
    "theorem LC_mem_torsion_of_finAddOrder {A : Type*} [AddCommGroup A] (x : A) (hx : IsOfFinAddOrder x) :\n"
    "    x ∈ Submodule.torsion ℤ A := by\n"
    "  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx\n"
    "  rw [Submodule.mem_torsion_iff]\n"
    "  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega)⟩, ?_⟩\n"
    "  show (n : ℤ) • x = 0\n"
    "  rw [natCast_zsmul]\n"
    "  exact hnx\n\n"
    "/-- LC42 (615217b5): a point of canonical height zero is torsion. Its multiples all have canonical height zero,\n"
    "so bounded naive height, so (Northcott) two of them coincide. -/\n"
    "theorem LC_torsion_of_canonicalHeight_zero (z : E.Point) (hz : z.canonicalHeight = 0) :\n"
    "    z ∈ Submodule.torsion ℤ E.Point := by\n"
    "  classical\n"
    "  obtain ⟨C, hC⟩ := canonical_spec E\n"
    "  have hbound : ∀ k : ℕ, ((k : ℤ) • z).mwNaiveHeight ≤ C / 3 := by\n"
    "    intro k\n"
    "    have h0 : ((k : ℤ) • z).canonicalHeight = 0 := by\n"
    "      rw [canonicalHeight_zsmul, hz, mul_zero]\n"
    "    have h2 := (abs_le.mp (hC ((k : ℤ) • z)).2).1\n"
    "    rw [← naiveHeight_eq_mw]\n"
    "    linarith\n"
    "  have hfin := Affine.finite_naiveHeight_le E (C / 3)\n"
    "  have hfin' : {Q : E.Point | Q.mwNaiveHeight ≤ C / 3}.Finite := by\n"
    "    convert hfin using 2 with Q\n"
    "    simp only [Set.mem_setOf_eq, naiveHeight_eq_mw]\n"
    "  haveI := hfin'.to_subtype\n"
    "  obtain ⟨k, k', hkk, heq⟩ := Finite.exists_ne_map_eq_of_infinite\n"
    "    (fun k : ℕ => (⟨(k : ℤ) • z, hbound k⟩ : {Q : E.Point | Q.mwNaiveHeight ≤ C / 3}))\n"
    "  have hfk : (k : ℤ) • z = (k' : ℤ) • z := congrArg Subtype.val heq\n"
    "  have hsub : ((k : ℤ) - (k' : ℤ)) • z = 0 := by rw [sub_smul, hfk, sub_self]\n"
    "  have hne : (k : ℤ) - (k' : ℤ) ≠ 0 := by omega\n"
    "  rw [Submodule.mem_torsion_iff]\n"
    "  exact ⟨⟨(k : ℤ) - (k' : ℤ), mem_nonZeroDivisors_of_ne_zero hne⟩, hsub⟩\n\n"
    "/-- LC42 (615217b5): THE REGULATOR UNDER AN ISOGENY (the half that needs no duality). For any homomorphism\n"
    "`φ : E(ℚ) → E'(ℚ)` that scales canonical heights by `d ≠ 0` (an isogeny of degree `d` does), between curves of\n"
    "equal rank `r`:  `d ^ r * Reg(E) = n² * Reg(E')` for a natural number `n > 0`. -/\n"
    "theorem LC_regulator_of_height_scaling (E' : Affine ℚ) [E'.IsElliptic] (φ : E.Point →+ E'.Point) (d : ℝ)\n"
    "    (hd : d ≠ 0) (hh : ∀ P : E.Point, (φ P).canonicalHeight = d * P.canonicalHeight)\n"
    "    (hrk : " + RK2 + " =\n      " + RK + ") :\n"
    "    ∃ n : ℕ, 0 < n ∧ d ^ " + RK + " * Affine.Point.regulator E =\n"
    "      (n : ℝ) ^ 2 * Affine.Point.regulator E' := by\n"
    "  classical\n"
    "  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb\n"
    "  set Pb : Fin (" + RK + ") → E.Point := Quotient.out ∘ b with hPb\n"
    "  have hmk : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (Pb i) = b i := fun i => Submodule.Quotient.mk_out _\n"
    "  -- a torsion combination of the basis lifts has zero coefficients\n"
    "  have hcomb : ∀ v : Fin (" + RK + ") → ℤ,\n"
    "      (∑ i, v i • Pb i) ∈ Submodule.torsion ℤ E.Point → v = 0 := by\n"
    "    intro v hv\n"
    "    have h : (Submodule.torsion ℤ E.Point).mkQ (∑ i, v i • Pb i) = 0 := by\n"
    "      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]\n"
    "      exact hv\n"
    "    simp only [map_sum, map_zsmul, hmk] at h\n"
    "    exact funext fun i => Fintype.linearIndependent_iff.mp b.linearIndependent v h i\n"
    "  have hindE : ∀ v : Fin (" + RK + ") → ℤ,\n"
    "      IsOfFinAddOrder (∑ i, v i • Pb i) → v = 0 :=\n"
    "    fun v hv => hcomb v (LC_mem_torsion_of_finAddOrder _ hv)\n"
    "  -- the images of the basis lifts are independent modulo torsion in E'\n"
    "  have hindE' : ∀ v : Fin (" + RK + ") → ℤ,\n"
    "      IsOfFinAddOrder (∑ i, v i • φ (Pb i)) → v = 0 := by\n"
    "    intro v hv\n"
    "    have hφ : ∑ i, v i • φ (Pb i) = φ (∑ i, v i • Pb i) := by simp [map_sum, map_zsmul]\n"
    "    rw [hφ] at hv\n"
    "    have ht := LC_mem_torsion_of_finAddOrder _ hv\n"
    "    have h0 : (φ (∑ i, v i • Pb i)).canonicalHeight = 0 := by\n"
    "      have h := canonicalHeight_add_torsion E' 0 _ ht\n"
    "      rw [zero_add, canonicalHeight_zero E'] at h\n"
    "      exact h\n"
    "    rw [hh] at h0\n"
    "    have hz : (∑ i, v i • Pb i).canonicalHeight = 0 := by\n"
    "      rcases mul_eq_zero.mp h0 with h | h\n"
    "      · exact absurd h hd\n"
    "      · exact h\n"
    "    exact hcomb v (LC_torsion_of_canonicalHeight_zero E _ hz)\n"
    "  -- the pairing scales by d, so the Gram matrix of the images is d times the Gram matrix of the basis\n"
    "  have hpair : ∀ x y : E.Point, (φ x).neronTatePairing (φ y) = d * x.neronTatePairing y := by\n"
    "    intro x y\n"
    "    unfold Affine.Point.neronTatePairing\n"
    "    rw [← map_add, hh, hh, hh]\n"
    "    ring\n"
    "  have hGram : Affine.Point.neronTateMatrix (fun i => φ (Pb i)) = d • Affine.Point.neronTateMatrix Pb := by\n"
    "    ext i j\n"
    "    rw [Matrix.smul_apply, smul_eq_mul]\n"
    "    exact hpair (Pb i) (Pb j)\n"
    "  obtain ⟨n0, hn0, hdet0⟩ := gram_index_sq_any_rank E rfl Pb hindE\n"
    "  have hreg0 : 0 ≤ Affine.Point.regulator E := by\n"
    "    unfold Affine.Point.regulator\n"
    "    exact abs_nonneg _\n"
    "  have hdetnn : 0 ≤ (Affine.Point.neronTateMatrix Pb).det := by\n"
    "    rw [hdet0]\n"
    "    exact mul_nonneg (sq_nonneg _) hreg0\n"
    "  have hRegE : Affine.Point.regulator E = (Affine.Point.neronTateMatrix Pb).det := by\n"
    "    unfold Affine.Point.regulator\n"
    "    exact abs_of_nonneg hdetnn\n"
    "  obtain ⟨n, hn, hdet⟩ := gram_index_sq_any_rank E' hrk (fun i => φ (Pb i)) hindE'\n"
    "  refine ⟨n, hn, ?_⟩\n"
    "  rw [← hdet, hGram, Matrix.det_smul, Fintype.card_fin, hRegE]\n\n")


def main() -> int:
    tag = ("LC42a (Gemini answer route 3, duality-free half; fire with: bash LC/lc_fire.sh --priv "
           "LC42a_fullBSD_Q.lean): canonical height zero => torsion; the regulator under any height-scaling "
           "homomorphism: d^r * Reg(E) = n^2 * Reg(E').")
    out = os.path.join(HERE, "spec_LC42a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": ANCHOR, "new": THM + ANCHOR}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
