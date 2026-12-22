-- v2 after T30a (torsion_int on toAddSubgroup; FullBSDTower. prefix).  KERNEL-CONFIRMED by the parent in T31a (18:43):
--   torsion route (a): obtain from Submodule.mem_torsion_iff, then isOfFinAddOrder_iff_zsmul_eq_zero.mpr
--   torsion route (b): rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
--   and the call FullBSDTower.pairing_eq_index_sq_mul_reg (namespace-qualified).  Gram_index_sq_r1 CLOSED in T31a.
-- FILL for `?Gram_index_sq_r1` (S4:1954), Obligation Master round 76.
-- Goal: ∃ n, 0 < n ∧ (Affine.Point.neronTateMatrix P).det = ↑n ^ 2 * Affine.Point.regulator E
-- Context: hr : 0 < finrank ℤ E.Point, h1 : finrank ℤ E.Point < 2, P : Fin (finrank) → E.Point,
--          hPind : ∀ v : Fin (finrank) → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0.
-- Route: the 1×1 Gram determinant is ⟨P₀,P₀⟩ (Matrix.det_unique), P₀ is non-torsion (hPind with v ≡ 1), and the
-- KERNEL-ACCEPTED rank-one lemma pairing_eq_index_sq_mul_reg (already in this spine, K13+) gives n.
-- Its rank hypothesis is on E.Point ⧸ torsion: reuse your L4 route (finrank_quotient_add_finrank + torsion rank 0),
-- or finrank_quotient_torsion_eq + Submodule.torsion_int (round 61).  Names pin-checked except where marked.
          · have hr1 : Module.finrank ℤ E.Point = 1 := by omega
            haveI : Unique (Fin (Module.finrank ℤ E.Point)) := ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (by omega)⟩
            set P0 := P default with hP0def
            have hP0 : P0 ∉ Submodule.torsion ℤ E.Point := by
              intro ht
              have hfin : IsOfFinAddOrder P0 := by
                -- Submodule.torsion_int : torsion ℤ M = (AddCommGroup.torsion M).toIntSubmodule;
                -- membership of AddCommGroup.torsion is IsOfFinAddOrder (AddCommGroup.mem_torsion: to_additive, UNSURE name)
                -- torsion_int is stated on .toAddSubgroup (T30a:1939): restate ht there first (definitional)
                have ht' : P0 ∈ (Submodule.torsion ℤ E.Point).toAddSubgroup := ht
                rw [Submodule.torsion_int] at ht'
                exact ht'
              have := hPind (fun _ => 1) (by simpa [Finset.univ_unique, P0] using hfin)
              exact one_ne_zero (congrFun this default)
            have hq1 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 1 := ?Gram_r1_quotient_rank
            -- the lemma lives in namespace FullBSDTower (T30a:1952 Unknown identifier); fullBSD_Q is in FullBSDQ
            obtain ⟨n, hn, h⟩ := FullBSDTower.pairing_eq_index_sq_mul_reg E hq1 P0 hP0
            refine ⟨n, hn, ?_⟩
            rw [Matrix.det_unique]
            exact h
