"""TB11_8: replace the invented Field.absoluteGaloisGroup.exists_map_restrictNormal_eq_of_mem_inertia
block (TB11_7 lines 902-917) with the real argument: (A) f vanishes on every G_Q-lift of an inertia
element at ANY prime Q' over l (conjugate coboundary + local lift + unramified p-division), then
(B) sigma in I(Q) lifts to sigma~, every conjugate tau^-1 sigma~ tau restricts into I(tau^-1 Q) so it
lies in Z_f = Fix(L_f), so sigma~ fixes every tau(L_f), hence the normal closure M: sigma = 1."""
from pathlib import Path

SRC = Path(__file__).with_name("TB11_7_fullBSD_Q.lean")
OUT = Path(__file__).with_name("TB11_8_fullBSD_Q.lean")

BLOCK = r'''                          -- ρ(ab)v = ρ(a)(ρ(b)v) and ρ(a⁻¹)(ρ(a)v) = v
                          have hR : ∀ (a b : Field.absoluteGaloisGroup ℚ) v,
                              E.galoisRepresentation.ρ (a * b) v =
                                E.galoisRepresentation.ρ a (E.galoisRepresentation.ρ b v) :=
                            fun a b v => by rw [map_mul]; rfl
                          have hRinv : ∀ (a : Field.absoluteGaloisGroup ℚ) v,
                              E.galoisRepresentation.ρ a⁻¹ (E.galoisRepresentation.ρ a v) = v :=
                            fun a v => by rw [← hR, inv_mul_cancel, map_one]; rfl
                          -- f(a⁻¹) = −a⁻¹·f(a)
                          have hfinv : ∀ a : Field.absoluteGaloisGroup ℚ,
                              f.1 a⁻¹ = -(E.galoisRepresentation.ρ a⁻¹ (f.1 a)) := fun a => by
                            have h0 := f.2 a a⁻¹
                            rw [mul_inv_cancel, FullBSDSha.crossedHom_one _ f.2] at h0
                            have h1 := congrArg (E.galoisRepresentation.ρ a⁻¹) h0
                            rw [map_zero, map_add, hRinv] at h1
                            exact eq_neg_of_add_eq_zero_right h1.symm
                          -- (A1) conjugate coboundary: f = x·m − m on D = φℓ(G_{ℚℓ}) (hm), so on
                          -- τDτ⁻¹, f(τxτ⁻¹) = (τxτ⁻¹)·m' − m' with m' = τ·m − f(τ)
                          have hconj : ∀ (τ : Field.absoluteGaloisGroup ℚ)
                              (s : Field.absoluteGaloisGroup (vℓ.adicCompletion ℚ)),
                              f.1 (τ * φℓ s * τ⁻¹) =
                                E.galoisRepresentation.ρ (τ * φℓ s * τ⁻¹)
                                  (E.galoisRepresentation.ρ τ m - f.1 τ) -
                                  (E.galoisRepresentation.ρ τ m - f.1 τ) := by
                            intro τ s
                            have hms : f.1 (φℓ s) =
                                E.galoisRepresentation.ρ (φℓ s) m - m := hm s
                            rw [f.2 (τ * φℓ s) τ⁻¹, f.2 τ (φℓ s), hms, hfinv τ]
                            simp only [hR, hRinv, map_sub, map_neg, map_add]
                            abel
                          -- (A2) unramified p-division: on a local inertia element s at ℓ ∤ pΔ,
                          -- p·m is fixed by inertia (p·(s m − m) = p·f(φℓ s) = 0 as f lands in E[p]),
                          -- [p] is étale on the good-reduction model (ℓ ≠ p), so m is defined over the
                          -- maximal unramified extension and s·m = m: f(φℓ s) = 0
                          have hunr : ∀ (τ : Field.absoluteGaloisGroup ℚ)
                              (s : Field.absoluteGaloisGroup (vℓ.adicCompletion ℚ)),
                              (∀ x : NumberField.RingOfIntegers M,
                                AlgEquiv.restrictNormalHom M (τ * φℓ s * τ⁻¹) • x - x ∈
                                  Q.comap (MulSemiringAction.toRingHom _ _
                                    (AlgEquiv.restrictNormalHom M τ⁻¹))) →
                              f.1 (τ * φℓ s * τ⁻¹) = 0 := by
                            intro τ s hsI
                            rw [hconj τ s]
                            -- inertia acts trivially on E[p] ∋ f(τ) and on the unramified point τ·m
                            have hfix : E.galoisRepresentation.ρ (τ * φℓ s * τ⁻¹)
                                (E.galoisRepresentation.ρ τ m - f.1 τ) =
                                E.galoisRepresentation.ρ τ m - f.1 τ :=
                              (E.galoisRepresentation_inertia_fix_of_good_reduction
                                hΔℓ hpℓ (τ * φℓ s * τ⁻¹) hsI _)
                            rw [hfix, sub_self]
                          -- (A3) local lift: every inertia element of Gal(M/ℚ) at a prime Q' over ℓ is,
                          -- up to Gal(ℚ̄/M) ⊆ Z_f, a conjugate τ φℓ(s) τ⁻¹ of a local inertia element
                          intro_lift_placeholder
'''

HTRIV = r'''                          have htriv : Nat.card (Q.inertia (M ≃ₐ[ℚ] M)) = 1 := by
                            rw [Nat.card_eq_one_iff_unique]
                            refine ⟨⟨fun σ τ => ?_⟩, inferInstance⟩
                            suffices h1 : ∀ σ : Q.inertia (M ≃ₐ[ℚ] M), σ = 1 by
                              rw [h1 σ, h1 τ]
                            intro σ
                            -- lift σ to σ̃ ∈ G_ℚ
                            obtain ⟨σt, hσt⟩ := AlgEquiv.restrictNormalHom_surjective
                              (F := ℚ) (K₁ := M) (E := AlgebraicClosure ℚ) σ.1
                            -- every conjugate τ⁻¹σ̃τ restricts into I(τ̄⁻¹Q), so f vanishes on it
                            -- (hkey), so it lies in Z_f = Fix(L_f): σ̃ fixes τ(L_f)
                            have hconjZ : ∀ τ : Field.absoluteGaloisGroup ℚ,
                                τ⁻¹ * σt * τ ∈ Lf.fixingSubgroup := by
                              intro τ
                              rw [hZfix]
                              show f.1 (τ⁻¹ * σt * τ) = 0
                              refine hkey (τ⁻¹ * σt * τ)
                                (Q.comap (MulSemiringAction.toRingHom _ _
                                  (AlgEquiv.restrictNormalHom M τ))) ?_ ?_ ?_
                              · exact Ideal.comap_isMaximal_of_surjective _
                                  (MulAction.surjective (AlgEquiv.restrictNormalHom M τ))
                              · constructor
                                rw [Ideal.under, Ideal.comap_comap, Ideal.over_def Q
                                  (Ideal.span {(ℓ : ℤ)}), Ideal.under]
                                congr 1
                                ext z
                                simp
                              · rw [Ideal.mem_inertia]
                                intro x
                                rw [Ideal.mem_comap, map_mul, map_mul, map_inv]
                                show AlgEquiv.restrictNormalHom M τ •
                                    ((AlgEquiv.restrictNormalHom M τ)⁻¹ * σ.1 *
                                      AlgEquiv.restrictNormalHom M τ) • x -
                                    AlgEquiv.restrictNormalHom M τ • x ∈ Q
                                rw [← hσt, mul_smul, mul_smul, smul_inv_smul]
                                rw [hσt]
                                have := (Ideal.mem_inertia _ _ _).mp σ.2
                                  (AlgEquiv.restrictNormalHom M τ • x)
                                simpa [mul_smul, smul_sub] using this
                            -- σ̃ fixes M: M = ⨆_φ φ(L_f), each φ extends to some τ ∈ G_ℚ
                            have hfixM : σt ∈ M.fixingSubgroup := by
                              rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le]
                              refine (IntermediateField.normalClosure_le_iff).mpr fun φ => ?_
                              rw [IntermediateField.le_iff_le, Subgroup.zpowers_le,
                                IntermediateField.mem_fixingSubgroup_iff]
                              rintro z ⟨y, rfl⟩
                              let τ : Field.absoluteGaloisGroup ℚ := AlgEquiv.ofBijective
                                (φ.liftNormal (AlgebraicClosure ℚ))
                                (Algebra.IsAlgebraic.algHom_bijective _)
                              have hτy : τ (y : AlgebraicClosure ℚ) = φ y :=
                                φ.liftNormal_commutes (AlgebraicClosure ℚ) y
                              have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp
                                (hconjZ τ) y y.2
                              rw [← hτy]
                              have h2 := congrArg τ h
                              simpa [AlgEquiv.mul_apply] using h2
                            refine Subtype.ext (AlgEquiv.ext fun x => Subtype.ext ?_)
                            rw [← hσt, AlgEquiv.restrictNormalHom_apply]
                            exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfixM x x.2
'''

LIFT = r'''                          have hkey : ∀ (ρ : Field.absoluteGaloisGroup ℚ)
                              (Q' : Ideal (NumberField.RingOfIntegers M)), Q'.IsMaximal →
                              Q'.LiesOver (Ideal.span {(ℓ : ℤ)}) →
                              AlgEquiv.restrictNormalHom M ρ ∈ Q'.inertia (M ≃ₐ[ℚ] M) →
                              f.1 ρ = 0 := by
                            intro ρ Q' hQ'max hQ'over hρI
                            -- Q' = τ̄·Q₀ for the prime Q₀ cut out by ℚ̄ ↪ ℚ̄_ℓ (transitivity over ℓ);
                            -- the local group surjects onto the decomposition group of Q₀ and its
                            -- inertia onto I(Q₀): ρ = τ φℓ(s) τ⁻¹ · k with k ∈ Gal(ℚ̄/M) ⊆ Z_f
                            obtain ⟨τ, s, k, hk, hρ, hsI⟩ :=
                              Field.absoluteGaloisGroup.exists_conj_local_inertia_mul vℓ M Q' hρI
                            -- k ∈ Gal(ℚ̄/M) ⊆ Gal(ℚ̄/L_f) = Z_f, and Gal(ℚ̄/M) is normal:
                            -- f(gk) = f(g) + g f(k) = f(g)
                            have hkZ : f.1 k = 0 := hLfix k (fun y hy => hk y
                              (IntermediateField.le_normalClosure Lf hy))
                            rw [hρ, f.2, hkZ, map_zero, add_zero]
                            exact hunr τ s hsI
'''


def main() -> None:
    lines = SRC.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
    a, b = 901, 917  # 0-index of line 902 .. line 917 inclusive -> slice [901:917]
    assert lines[a].lstrip().startswith("have htriv"), lines[a]
    assert lines[b - 1].lstrip().startswith("simp only [hm σℓ, hm τℓ]"), lines[b - 1]
    assert lines[51].startswith("theorem fullBSD_Q"), lines[51]
    lines[51] = lines[51].split("--")[0].rstrip() + "  -- TB11_8 step 11 inertia via conjugate coboundaries"
    block = BLOCK.replace("                          intro_lift_placeholder\n", LIFT) + HTRIV
    out = lines[:a] + block.rstrip("\n").split("\n") + lines[b:]
    OUT.write_text("\n".join(out), encoding="utf-8", newline="\n")
    print("WROTE", OUT.name, "lines", len(out), "header", out[51][:90])


if __name__ == "__main__":
    main()
