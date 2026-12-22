-- PLAN for `?Gram_index_sq_r2` / `?Gram_index_sq_r3` (any rank r), Obligation Master round 2 of kbk set (12-21 19:0x).
-- Goal shape (as for r1): ∃ n, 0 < n ∧ (Affine.Point.neronTateMatrix P).det = ↑n ^ 2 * Affine.Point.regulator E
-- with P : Fin r → E.Point independent mod torsion (RADCOM.independent), r = finrank.
-- ONE lemma for every r closes both holes.  Spine tools already present (T37a): neronTate_add_left (644),
-- neronTate_comm (650), neronTate_self (654), neronTate_sum_left (660), canonicalHeight_add_torsion (833),
-- pairing_eq_index_sq_mul_reg (844, the r = 1 case).  Two named pieces:
--
-- (A) gram_change_of_basis  [CLASSIC, algebra]: with b := Module.finBasis ℤ (E.Point ⧸ torsion),
--     Pb := Quotient.out ∘ b, M i j := b.repr (mk (P i)) j : ℤ, then
--       neronTateMatrix P = M.map (↑) * neronTateMatrix Pb * (M.map (↑))ᵀ
--     because P i − Σ_j M i j • Pb j ∈ torsion (Module.Basis.sum_repr + Submodule.Quotient.mk_out), the pairing is
--     ℤ-bilinear (neronTate_sum_left + neronTate_comm) and kills torsion: N•t = 0 ⇒ N⟨t,y⟩ = ⟨N•t,y⟩ = 0.
--     Then Matrix.det_mul, Matrix.det_transpose: det Gram(P) = (det M)² · det Gram(Pb), and
--     det M ≠ 0 because P is independent mod torsion (a nonzero kernel vector of M contradicts hPind).
--
-- (B) gram_det_nonneg  [CLASSIC, analysis]: 0 ≤ det (neronTateMatrix Pb).  The quadratic form
--     q(x) = xᵀ G x equals ĥ(Σ xᵢ Pbᵢ) ≥ 0 for x ∈ ℤʳ (neronTate_self + canonicalHeight_nonneg + bilinearity),
--     hence on ℚʳ (scale by a common denominator: ĥ(N•z) = N²ĥ(z), canonicalHeight_nsmul), hence on ℝʳ (ℚʳ dense,
--     q continuous) ⇒ G positive semidefinite ⇒ det G ≥ 0 (Matrix.PosSemidef.det_nonneg).
--     Then regulator E = |det G(Pb)| = det G(Pb), and n := (det M).natAbs gives the goal (Int.natAbs_sq).
--
-- Cost: (A) medium (one ext + two sums), (B) medium (density argument).  NOT "small" as route_table first said.
theorem gram_index_sq_any_rank (hrk : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = Module.finrank ℤ E.Point)
    (P : Fin (Module.finrank ℤ E.Point) → E.Point)
    (hPind : ∀ v : Fin (Module.finrank ℤ E.Point) → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) :
    ∃ n : ℕ, 0 < n ∧ (Affine.Point.neronTateMatrix P).det = (n : ℝ) ^ 2 * Affine.Point.regulator E := by
  obtain ⟨M, hMdet, hG⟩ := ?gram_change_of_basis     -- (A)
  have hnn : 0 ≤ (Affine.Point.neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ _)).det := ?gram_det_nonneg  -- (B)
  exact ?gram_assemble   -- det_mul, det_transpose, regulator = |det| = det, n := M.det.natAbs
