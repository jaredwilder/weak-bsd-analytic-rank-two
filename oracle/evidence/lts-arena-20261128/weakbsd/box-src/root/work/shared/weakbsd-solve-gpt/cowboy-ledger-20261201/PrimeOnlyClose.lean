import ZetaPrime
/-! Corrected prime-only central residue law. No equality with raw prime sums is asserted
outside their convergence half-plane. Symmetric-square and Tate continuations must
have the indicated actual agreement and residues. -/
namespace CowboySymSquare
open Campaign3Inverse Complex Filter
open scoped Topology

noncomputable def ContinuedPrime (E : WeierstrassCurve ℚ) (L S T : ℂ → ℂ) (z : ℂ) : ℂ :=
  ContinuedPrimeSquare E L z - S z + T z

theorem continued_prime_agrees (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L S T : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hS : ∀ s : ℂ, 3/2 < s.re → S s = SymPrimePart E s)
    (hT : ∀ s : ℂ, 3/2 < s.re → T s = TatePrimePart E s)
    (s : ℂ) (hs : 3/2 < s.re) :
    ContinuedPrime E L S T s = PrimePart E s := by
  unfold ContinuedPrime
  rw [continued_prime_square_agrees E L hL s hs,hS s hs,hT s hs,
    square_part_split E s (by linarith)]
  ring

theorem continued_prime_residue (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L S T : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (n : ℤ) (hn : meromorphicOrderAt L 1 = n)
    (hS : Tendsto (fun t : ℝ => ((t:ℂ)-1)*S t) (𝓝[>] (1:ℝ)) (𝓝 0))
    (hT : Tendsto (fun t : ℝ => ((t:ℂ)-1)*T t) (𝓝[>] (1:ℝ)) (𝓝 (1/2:ℂ))) :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrime E L S T t)
      (𝓝[>] (1:ℝ)) (𝓝 ((1/2:ℂ)-(n:ℂ))) := by
  have h := ((continued_prime_square_residue E L hL n hn).sub hS).add hT
  rw [sub_zero,add_comm,← sub_eq_add_neg] at h
  apply h.congr'
  filter_upwards [] with t
  unfold ContinuedPrime
  ring

theorem weakBSD_iff_prime_only (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L S T : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hS : Tendsto (fun t : ℝ => ((t:ℂ)-1)*S t) (𝓝[>] (1:ℝ)) (𝓝 0))
    (hT : Tendsto (fun t : ℝ => ((t:ℂ)-1)*T t) (𝓝[>] (1:ℝ)) (𝓝 (1/2:ℂ))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrime E L S T t)
        (𝓝[>] (1:ℝ)) (𝓝 ((1/2:ℂ)-(Module.finrank ℤ E.Point:ℂ))) := by
  constructor
  · rintro ⟨L',hL',hr⟩
    have h := meromorphicOrderAt_congr (hL.unique hL' 1)
    rw [hr] at h
    have he : meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point:ℤ):WithTop ℤ) := by
      exact_mod_cast h
    simpa using continued_prime_residue E L S T hL (Module.finrank ℤ E.Point:ℤ) he hS hT
  · intro h
    obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
    have he := tendsto_nhds_unique (continued_prime_residue E L S T hL n hn hS hT) h
    have hn' : n = (Module.finrank ℤ E.Point:ℤ) := by
      have hh : (n:ℂ) = (Module.finrank ℤ E.Point:ℂ) := by linear_combination -he
      exact_mod_cast hh
    refine ⟨L,hL,?_⟩
    rw [hn,hn']
    rfl

/-- All analytic corrections explicitly separated. The open part is genuine continuation,
the true symmetric-square/Tate correction and the arithmetic prime-layer law. -/
def PrimeOnlyLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L S T : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (∀ s : ℂ, 3/2 < s.re → S s = SymPrimePart E s) ∧
      (∀ s : ℂ, 3/2 < s.re → T s = TatePrimePart E s) ∧
      Tendsto (fun t : ℝ => ((t:ℂ)-1)*S t) (𝓝[>] (1:ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => ((t:ℂ)-1)*T t) (𝓝[>] (1:ℝ)) (𝓝 (1/2:ℂ)) ∧
      Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrime E L S T t)
        (𝓝[>] (1:ℝ)) (𝓝 ((1/2:ℂ)-(Module.finrank ℤ E.Point:ℂ)))

theorem full_from_prime_only (h : PrimeOnlyLaw) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,S,T,hL,hsa,hta,hS,hT,hr⟩ := h E
  exact (weakBSD_iff_prime_only E L S T hL hS hT).mpr hr

#print axioms continued_prime_agrees
#print axioms continued_prime_residue
#print axioms weakBSD_iff_prime_only
#print axioms full_from_prime_only
end CowboySymSquare
