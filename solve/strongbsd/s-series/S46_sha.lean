  case sha =>
    -- (a) finite exponent: Sha ⊆ H¹(G_ℚ, E), every class of a profinite H¹ is torsion; a finitely
    --     generated torsion abelian group has a finite exponent
    have htors : AddMonoid.IsTorsion E.tateShafarevich := ?h1_torsion
    have hfg : AddGroup.FG E.tateShafarevich := ?sha_finitely_generated
    have hexp : AddMonoid.ExponentExists E.tateShafarevich := by
      obtain ⟨S, hS⟩ := hfg.out
      refine ⟨∏ s ∈ S, addOrderOf (s : E.tateShafarevich), ?_, ?_⟩
      · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => (htors s).addOrderOf_pos.ne')
      · intro x
        have hx : x ∈ AddSubgroup.closure (S : Set E.tateShafarevich) := by rw [hS]; trivial
        refine AddSubgroup.closure_induction (fun s hs => ?_) (by simp) (fun a b _ _ ha hb => by
          rw [smul_add, ha, hb, add_zero]) (fun a _ ha => by rw [smul_neg, ha, neg_zero]) hx
        exact (Finset.dvd_prod_of_mem _ hs).elim fun k hk => by
          rw [hk, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
    obtain ⟨n, hn, hkill⟩ := hexp
    -- (b) Sha[n] is the image of the finite n-Selmer group (0 → E/nE → Sel_n → Sha[n] → 0)
    -- the finite target: Stoll's number-field Selmer group ℚ(S, n), S = bad primes ∪ primes over n,
    -- finite by finite_selmerGroup (ℤ is a PID and ℤˣ is finite); the descent coboundary maps the
    -- product of such groups over the 2-torsion field onto Sha[n]
    let Sbad : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) := ?bad_primes
    have hSfin : Sbad.Finite := ?bad_primes_finite
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI hSelFin := IsDedekindDomain.finite_selmerGroup (NumberField.RingOfIntegers ℚ) (K := ℚ)
      (S := Sbad) (n := n) hSfin
    have hsel : ∃ f : IsDedekindDomain.selmerGroup (K := ℚ) (S := Sbad) (n := n) →
        {x : E.tateShafarevich // n • x = 0}, Function.Surjective f := ?coboundary_onto
    obtain ⟨f, hf⟩ := hsel
    have htors_fin : Set.Finite {x : E.tateShafarevich | n • x = 0} := by
      haveI : Finite {x : E.tateShafarevich // n • x = 0} := Finite.of_surjective f hf
      exact Set.finite_coe_iff.mp ‹Finite {x : E.tateShafarevich // n • x = 0}›
    have huniv : (Set.univ : Set E.tateShafarevich) = {x | n • x = 0} := by
      ext x; simp [hkill x]
    rw [← Set.finite_univ_iff, huniv]
    exact htors_fin
