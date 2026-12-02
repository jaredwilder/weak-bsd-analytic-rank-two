import FiniteMatrixFacts
/-! An irreducible two-dimensional F3 representation contains -I.
The group argument uses only the finite local certificates, never
enumerates arbitrary subgroups or assumes a scalar in the image. -/
namespace CrossCloseF3
theorem I_act (v : V) : act I v=v := by
  rcases v with ⟨x,y⟩
  simp [act,I]
theorem mul_I (A : M) : mul A I=A := by
  apply act_inj
  intro v
  rw [mul_act,I_act]
theorem square_act (A : M) (h : pow A 2=I) (v : V) :
    act A (act A v)=v := by
  have hh := congrArg (fun M => act M v) h
  simpa only [pow,mul_act,I_act] using hh

theorem scalar_or_stable_line {G : Type} [Group G]
    (rho : G → M)
    (h1 : rho 1=I)
    (hm : ∀ g h : G, rho (g*h)=mul (rho g) (rho h))
    (hg : ∀ g, good (rho g)) :
    (∃ g, rho g=negI) ∨ ∃ v : V, v≠0 ∧ ∀ g, stable (rho g) v := by
  classical
  by_cases hscalar : ∃ g, rho g=negI
  · exact Or.inl hscalar
  right
  have hp (g : G) (n : ℕ) : rho (g^n)=pow (rho g) n := by
    induction n with
    | zero => simpa [pow] using h1
    | succ n ih => rw [pow_succ',hm,ih,pow]
  have hbad (g : G) : ¬bad (rho g) := by
    intro hb
    rcases hb with h|h|h|h
    · exact hscalar ⟨g^1,(hp g 1).trans h⟩
    · exact hscalar ⟨g^2,(hp g 2).trans h⟩
    · exact hscalar ⟨g^3,(hp g 3).trans h⟩
    · exact hscalar ⟨g^4,(hp g 4).trans h⟩
  by_cases h3 : ∃ g, rho g≠I ∧ pow (rho g) 3=I
  · obtain ⟨g,hg1,hg3⟩ := h3
    obtain ⟨v,hv,hvfix⟩ := order3_fixed (rho g) (hg g) hg3
    refine ⟨v,hv,fun k => ?_⟩
    rcases order3_selection (rho g) (rho k) (hg g) (hg k) hg1 hg3
      (hbad k) v hv hvfix with hs|hb|hb
    · exact hs
    · exact (hbad (g*k) (by rwa [hm])).elim
    · exact (hbad (g^2*k) (by rwa [hm,hp])).elim
  have hsquare (g : G) : pow (rho g) 2=I := by
    rcases order_classification (rho g) (hg g) with h|h|h
    · exact h
    · by_cases he : rho g=I
      · rw [he]; decide
      · exact (h3 ⟨g,he,h⟩).elim
    · exact (hbad g h).elim
  by_cases hnon : ∃ g, rho g≠I
  · obtain ⟨g,hg1⟩ := hnon
    have hgneg : rho g≠negI := fun he => hscalar ⟨g,he⟩
    obtain ⟨v,hv,hfix,hline⟩ := reflection_line (rho g) (hg g) (hsquare g) hg1 hgneg
    refine ⟨v,hv,fun k => ?_⟩
    have hAB : pow (mul (rho g) (rho k)) 2=I := by rw [←hm]; exact hsquare (g*k)
    have hcomm : act (rho g) (act (rho k) v)=act (rho k) (act (rho g) v) := by
      have hh := square_act _ hAB (act (rho k) (act (rho g) v))
      simp only [mul_act,square_act _ (hsquare g),square_act _ (hsquare k)] at hh
      exact hh
    rw [hfix] at hcomm
    rcases hline _ hcomm with hz|he|he
    · exact (hg k v hv hz).elim
    · exact Or.inl he
    · exact Or.inr he
  · refine ⟨(1,0),by decide,fun g => ?_⟩
    have he : rho g=I := by by_contra hn; exact hnon ⟨g,hn⟩
    exact Or.inl (by rw [he,I_act])

#print axioms scalar_or_stable_line
end CrossCloseF3
