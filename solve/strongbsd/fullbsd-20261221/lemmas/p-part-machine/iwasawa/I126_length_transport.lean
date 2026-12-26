import Mathlib

/-! Lengths of localizations are invariant under the inclusion of a submodule with cofinite-by-a-unit index:
if c in S and c M is in N, the localized inclusion N_S -> M_S is a bijection, so the two have the same
length over S^-1 R. Used for M[b] in M at a prime pi not dividing c (b c killing M): the characteristic
exponent ord_pi(M[b]) = ord_pi(M). -/

/-- generic: an R-linear equivalence of S^-1 R-modules preserves S^-1 R-length. -/
theorem length_eq_of_R_equiv {R L V W : Type*} [CommRing R] (S : Submonoid R) [CommRing L] [Algebra R L]
    [IsLocalization S L] [AddCommGroup V] [Module R V] [Module L V] [IsScalarTower R L V]
    [AddCommGroup W] [Module R W] [Module L W] [IsScalarTower R L W] (f : V ≃ₗ[R] W) :
    Module.length L V = Module.length L W :=
  (f.extendScalarsOfIsLocalization S L).length_eq

/-- the localized inclusion of N into M is bijective when some c in S maps M into N. -/
theorem localized_inclusion_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (N : Submodule R M) (c : R) (hc : c ∈ S) (hcN : ∀ x : M, c • x ∈ N) :
    Function.Bijective (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S N)
      (LocalizedModule.mkLinearMap S M) N.subtype) := by
  refine ⟨IsLocalizedModule.map_injective S _ _ _ (Submodule.injective_subtype N), ?_⟩
  intro y
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M) y
  refine ⟨IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) ⟨c • m, hcN m⟩ (⟨c, hc⟩ * s), ?_⟩
  rw [IsLocalizedModule.map_mk']
  exact IsLocalizedModule.mk'_cancel_left (LocalizedModule.mkLinearMap S M) m ⟨c, hc⟩ s

/-- **the localizations of N and M have the same length** over any localization L of R at S. -/
theorem length_localized_submodule {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) [CommRing L] [Algebra R L] [IsLocalization S L]
    [Module L (LocalizedModule S M)] [IsScalarTower R L (LocalizedModule S M)]
    (N : Submodule R M) [Module L (LocalizedModule S N)] [IsScalarTower R L (LocalizedModule S N)]
    (c : R) (hc : c ∈ S) (hcN : ∀ x : M, c • x ∈ N) :
    Module.length L (LocalizedModule S N) = Module.length L (LocalizedModule S M) :=
  length_eq_of_R_equiv S (LinearEquiv.ofBijective _ (localized_inclusion_bijective S N c hc hcN))

/-- concretely at a prime (Localization.AtPrime): ord_pi(M[b]) = ord_pi(M) when b c kills M, c not in P. -/
theorem length_torsionBy_localized {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] {b c : R} (hc : c ∉ P) (hk : ∀ x : M, (b * c) • x = 0) :
    Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (Submodule.torsionBy R M b)) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  length_localized_submodule P.primeCompl (Submodule.torsionBy R M b) c hc (fun x => by
    rw [Submodule.mem_torsionBy_iff, ← mul_smul]; exact hk x)

#print axioms length_eq_of_R_equiv
#print axioms length_torsionBy_localized
