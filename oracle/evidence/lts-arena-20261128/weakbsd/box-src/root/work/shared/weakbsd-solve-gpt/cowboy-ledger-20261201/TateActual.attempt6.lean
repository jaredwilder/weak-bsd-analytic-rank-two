import GoodCofinite
namespace CowboySymSquare
open Campaign3Inverse FearlessGlobalRecurrence Complex Filter
open scoped Topology Classical
noncomputable def zetaTerm (s : ℂ) (p : Nat.Primes) : ℂ :=
  LSeries.term primeVM (2*s-1) p.val

theorem zetaTerm_formula (s : ℂ) (p : Nat.Primes) :
    zetaTerm s p = log (p.val:ℂ)/(p.val:ℂ)^(2*s-1) := by
  rw [zetaTerm,LSeries.term_of_ne_zero p.prop.ne_zero,primeVM,if_pos p.prop,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop,Complex.natCast_log]

theorem zetaTerm_summable (s : ℂ) (hs : 1 < s.re) : Summable (zetaTerm s) :=
  (primeVM_summable (2*s-1) (by simp; linarith)).comp_injective Subtype.val_injective

theorem zetaTerm_tsum (s : ℂ) : ∑' p, zetaTerm s p = LSeries primeVM (2*s-1) := by
  apply Subtype.val_injective.tsum_eq
  intro n hn
  by_cases hp : n.Prime
  · exact ⟨⟨n,hp⟩,rfl⟩
  · exfalso; apply hn; simp [primeVM,hp,LSeries.term]

theorem tateTerm_eq (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) :
    squareTerm (fun q => (quadratic E q.val q.prop:ℂ)) s p =
      if good E p.val p.prop then zetaTerm s p else 0 := by
  unfold squareTerm
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero)]
  change log (p.val:ℂ) * (quadratic E p.val p.prop:ℂ) / ((p.val^2:ℕ):ℂ)^s = _
  rw [quadratic_eq]
  split_ifs with hg
  · simp only [Int.cast_natCast,Nat.cast_pow]
    rw [zetaTerm_formula,← Complex.cpow_natCast (p.val:ℂ) 2,← Complex.cpow_mul s]
    · norm_num
      rw [Complex.cpow_sub (2*s) 1 (by exact_mod_cast p.prop.ne_zero),cpow_one]
      have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
      have hpow : (p.val:ℂ)^(2*s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff,hp]
      field_simp
    · have hh : Complex.log (p.val:ℂ) = (Real.log (p.val:ℝ):ℂ) := Complex.natCast_log.symm
      have hi := congrArg Complex.im hh
      rw [Complex.ofReal_im] at hi
      simp only [Complex.mul_im, Complex.ofNat_re, Complex.ofNat_im, mul_zero, zero_add, hi, zero_mul]
      linarith [Real.pi_pos]
    · have hh : Complex.log (p.val:ℂ) = (Real.log (p.val:ℝ):ℂ) := Complex.natCast_log.symm
      have hi := congrArg Complex.im hh
      rw [Complex.ofReal_im] at hi
      simp only [Complex.mul_im, Complex.ofNat_re, Complex.ofNat_im, mul_zero, zero_add, hi, zero_mul]
      linarith [Real.pi_pos]
  · simp

noncomputable def BadSet (E : WeierstrassCurve ℚ) [E.IsElliptic] : Finset Nat.Primes :=
  (bad_primes_finite E).toFinset

theorem badSet_mem (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    p ∈ BadSet E ↔ ¬good E p.val p.prop := (bad_primes_finite E).mem_toFinset

noncomputable def BadCorrection (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : ℂ) : ℂ :=
  ∑ p ∈ BadSet E, zetaTerm s p

theorem tate_prime_eq_zeta_sub (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 1 < s.re) :
    TatePrimePart E s = LSeries primeVM (2*s-1) - BadCorrection E s := by
  let f := zetaTerm s
  let g := ({p : Nat.Primes | ¬good E p.val p.prop} : Set Nat.Primes).indicator f
  have hsum : Summable f := zetaTerm_summable s hs
  have hgs : Summable g := hsum.indicator _
  have hG : ∑' p, g p = BadCorrection E s := by
    rw [tsum_eq_sum (s:=BadSet E) (fun p hp => by
      have hn : good E p.val p.prop := by
        by_contra hn
        exact hp ((badSet_mem E p).mpr hn)
      simp [g,Set.indicator,hn])]
    apply Finset.sum_congr rfl
    intro p hp
    exact Set.indicator_of_mem ((badSet_mem E p).mp hp) f
  rw [← zetaTerm_tsum s,← hG]
  change (∑' p, squareTerm (fun q => (quadratic E q.val q.prop:ℂ)) s p) =
    (∑' p, f p) - ∑' p, g p
  rw [← hsum.tsum_sub hgs]
  apply tsum_congr
  intro p
  rw [tateTerm_eq]
  by_cases hg : good E p.val p.prop <;> simp [hg,g,f,Set.indicator]

theorem bad_correction_zero_residue (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Tendsto (fun t:ℝ => ((t:ℂ)-1)*BadCorrection E t) (𝓝[>] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => ((t:ℂ)-1)*BadCorrection E t) 1 := by
    unfold BadCorrection
    have hp (p : Nat.Primes) : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hcont (p : Nat.Primes) : Continuous (fun t : ℝ => zetaTerm (t:ℂ) p) := by
      simp only [zetaTerm_formula]
      haveI : NeZero (p.val:ℂ) := ⟨hp p⟩
      have hpow : Continuous (fun t : ℝ => (p.val:ℂ)^(2*(t:ℂ)-1)) := by fun_prop
      exact continuous_const.div hpow (fun t => by simp [Complex.cpow_eq_zero_iff,hp p])
    fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_tate_half_residue (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*TatePrimePart E t) (𝓝[>] 1) (𝓝 (1/2:ℂ)) := by
  have h := zeta_prime_half_residue.sub (bad_correction_zero_residue E)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [tate_prime_eq_zeta_sub E _ (by simpa using ht)]
  ring

#print axioms zetaTerm_formula
#print axioms zetaTerm_summable
#print axioms zetaTerm_tsum
#print axioms tateTerm_eq
#print axioms badSet_mem
#print axioms tate_prime_eq_zeta_sub
#print axioms bad_correction_zero_residue
#print axioms actual_tate_half_residue
end CowboySymSquare
