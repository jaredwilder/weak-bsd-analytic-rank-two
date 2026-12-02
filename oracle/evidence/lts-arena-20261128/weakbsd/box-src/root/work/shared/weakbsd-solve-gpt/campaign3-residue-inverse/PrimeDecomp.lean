import HigherTail
/-! Exact prime, square and higher-power decomposition of the logarithmic
derivative; higher powers have zero central residue. -/
namespace Campaign3Inverse
set_option maxHeartbeats 400000
open Complex Filter
open scoped Topology BigOperators

def ppIndex (kp : ℕ × Nat.Primes) : ℕ := (kp.2:ℕ)^(kp.1+1)

theorem ppIndex_injective : Function.Injective ppIndex := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change (p:ℕ)^(i+1) = (q:ℕ)^(j+1) at h
  have hd : (p:ℕ) ∣ (q:ℕ)^(j+1) := h ▸ dvd_pow_self (p:ℕ) (by omega)
  have he : (p:ℕ) = (q:ℕ) :=
    ((Nat.dvd_prime q.2).mp (p.2.dvd_of_dvd_pow hd)).resolve_left p.2.ne_one
  have hpq : p = q := Subtype.ext he
  subst q
  have hi : i+1 = j+1 := Nat.pow_right_injective p.2.two_le h
  exact Prod.ext (by omega) rfl

theorem ppIndex_support (E : WeierstrassCurve ℚ) (s : ℂ) :
    Function.support (LSeries.term (Mangoldt E) s) ⊆ Set.range ppIndex := by
  intro n hn
  have h : IsPrimePow n := by
    by_contra hn'
    have hz := mangoldt_support E n hn'
    exact hn (by simp [LSeries.term,hz])
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff n).mp h
  refine ⟨(k-1,⟨p,hp⟩),?_⟩
  change p^(k-1+1) = n
  rw [Nat.sub_add_cancel (by omega),he]

noncomputable def PrimePart (E : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, LSeries.term (Mangoldt E) s (p:ℕ)
noncomputable def SquarePart (E : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, LSeries.term (Mangoldt E) s ((p:ℕ)^2)
noncomputable def HigherPart (E : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  ∑' pk : Nat.Primes × ℕ, LSeries.term (Mangoldt E) s ((pk.1:ℕ)^(pk.2+3))

theorem prime_decomposition (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 3/2 < s.re) :
    -logDeriv E.LSeries s = PrimePart E s + SquarePart E s + HigherPart E s := by
  let f : ℕ → ℂ := LSeries.term (Mangoldt E) s
  let g : ℕ × Nat.Primes → ℂ := f ∘ ppIndex
  have hf : Summable f := mangoldt_summable E s hs
  have hg : Summable g := hf.comp_injective ppIndex_injective
  have he : LSeries (Mangoldt E) s = ∑' kp : ℕ × Nat.Primes, g kp :=
    (ppIndex_injective.tsum_eq (ppIndex_support E s)).symm
  have h := (hg.tsum_prod).symm
  have houter : Summable (fun k : ℕ => ∑' p : Nat.Primes, g (k,p)) := hg.prod
  have hsplit := houter.sum_add_tsum_nat_add 2
  have htail : (∑' k : ℕ, ∑' p : Nat.Primes, g (k+2,p)) = HigherPart E s := by
    let t : Nat.Primes × ℕ → ℂ := fun pk => f ((pk.1:ℕ)^(pk.2+3))
    have ht : Summable t := higher_tail_summable E s (by linarith)
    let e := Equiv.prodComm ℕ Nat.Primes
    have hh' : Summable (t ∘ e) := ht.comp_injective e.injective
    calc
      _ = ∑' k : ℕ, ∑' p : Nat.Primes, (t ∘ e) (k,p) := by rfl
      _ = ∑' kp : ℕ × Nat.Primes, (t ∘ e) kp := hh'.tsum_prod.symm
      _ = ∑' pk : Nat.Primes × ℕ, t pk := e.tsum_eq t
      _ = HigherPart E s := rfl
  rw [← mangoldt_identity E s hs,he,← h,← hsplit,htail]
  simp [Finset.sum_range_succ,g,f,ppIndex,PrimePart,SquarePart]

theorem higher_uniform_bound (E : WeierstrassCurve ℚ) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖HigherPart E s‖ ≤ ∑' pk : Nat.Primes × ℕ, tailMajorant pk := by
  unfold HigherPart
  have h := (higher_tail_summable E s hs).norm
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun pk => local_tail_majorized E pk s hs) tail_majorant_summable)

theorem higher_zero_residue (E : WeierstrassCurve ℚ) :
    Tendsto (fun s : ℂ => (s-1)*HigherPart E s)
      (𝓝[{s : ℂ | 1 ≤ s.re}] 1) (𝓝 0) := by
  let C := ∑' pk : Nat.Primes × ℕ, tailMajorant pk
  have ht : Tendsto (fun s : ℂ => ‖s-1‖*C) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ => ‖s-1‖*C) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (higher_uniform_bound E s hs) (norm_nonneg _)

#print axioms ppIndex_injective
#print axioms ppIndex_support
#print axioms prime_decomposition
#print axioms higher_uniform_bound
#print axioms higher_zero_residue
end Campaign3Inverse
