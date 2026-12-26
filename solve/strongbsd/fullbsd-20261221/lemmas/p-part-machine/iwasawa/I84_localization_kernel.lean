import Mathlib

/-! The kernel of M -> M_(pi) is the (pi)-coprime torsion: the elements killed by some s outside (pi).
The first step of the global comparison map in the structure theorem for torsion Lambda-modules. -/

theorem mem_ker_localize_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (m : M) :
    LocalizedModule.mk m (1 : P.primeCompl) = 0 ↔ ∃ s : R, s ∉ P ∧ s • m = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, u.2, ?_⟩
    simpa [Submonoid.smul_def] using hu
  · rintro ⟨s, hs, hsm⟩
    exact ⟨⟨s, hs⟩, by simp [Submonoid.smul_def, hsm]⟩

/-- the same for the canonical linear map. -/
theorem mem_ker_mkLinearMap_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (m : M) :
    m ∈ LinearMap.ker (LocalizedModule.mkLinearMap P.primeCompl M) ↔ ∃ s : R, s ∉ P ∧ s • m = 0 := by
  rw [LinearMap.mem_ker, LocalizedModule.mkLinearMap_apply]
  exact mem_ker_localize_iff P m

/-- **elements dying at every height-one prime of the support**: if m maps to zero in M_(pi) for every
pi in a finite set S, then for each pi in S some s_pi outside (pi) kills m. -/
theorem ker_localize_all {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Finset R) (hS : ∀ π ∈ S, (Ideal.span {π}).IsPrime) (m : M)
    (hm : ∀ π (hπ : π ∈ S), haveI := hS π hπ
      LocalizedModule.mk m (1 : (Ideal.span {π}).primeCompl) = 0) :
    ∀ π ∈ S, ∃ s : R, s ∉ Ideal.span {π} ∧ s • m = 0 := by
  intro π hπ
  haveI := hS π hπ
  exact (mem_ker_localize_iff (Ideal.span {π}) m).mp (hm π hπ)

#print axioms mem_ker_localize_iff
#print axioms ker_localize_all
