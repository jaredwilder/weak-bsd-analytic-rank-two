import HasseLog
/-! Exact local reciprocal roots and Newton power sums. The root
construction follows the credited audited Hasse proof. -/
namespace Campaign3Inverse
open NumberField IsDedekindDomain ArithmeticFunction Complex
open scoped ComplexConjugate Classical

theorem roots_of_trace (a : ℝ) (p : ℝ) (hp : 0 ≤ p) (ha : a^2 ≤ 4*p) :
    ∃ α β : ℂ, α+β = (a:ℂ) ∧ α*β = (p:ℂ) ∧
      ‖α‖ ≤ Real.sqrt p ∧ ‖β‖ ≤ Real.sqrt p := by
  let α : ℂ := ⟨a/2,Real.sqrt (p-(a/2)^2)⟩
  have hn : Complex.normSq α = p := by
    simp only [Complex.normSq_apply,α,← sq]
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hnorm : ‖α‖ = Real.sqrt p := by rw [Complex.norm_def,hn]
  have hsum : α + conj α = (a:ℂ) := by
    rw [Complex.add_conj]
    simp [α]
    ring
  exact ⟨α,conj α,hsum,by simp [Complex.mul_conj,hn],
    hnorm.le,by rw [Complex.norm_conj]; exact hnorm.le⟩

theorem elliptic_roots (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ α β : ℂ, α+β = (E.LFunction p:ℂ) ∧
      α*β = (FearlessGlobalRecurrence.quadratic E p hp:ℂ) ∧
      ‖α‖ ≤ Real.sqrt p ∧ ‖β‖ ≤ Real.sqrt p := by
  let v := FearlessGlobalRecurrence.place p hp
  let W := E.baseChange (v.adicCompletion ℚ)
  let R := v.adicCompletionIntegers ℚ
  have he : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ))
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  have hc : Nat.card (IsLocalRing.ResidueField R) = p := (qcard v).trans he
  have htrace : E.LFunction p = FearlessRecurrence.localTrace R W := by
    have hh := FearlessGlobalRecurrence.global_prime_power_eq E p 1 hp
    rw [pow_one] at hh
    exact hh.trans (FearlessRecurrence.actual_local_recurrence R W).2.1
  have hb : FearlessGlobalRecurrence.quadratic E p hp = FearlessRecurrence.localQuadratic R W := rfl
  rw [htrace,hb]
  unfold FearlessRecurrence.localTrace FearlessRecurrence.localQuadratic
  have hsq : 1 ≤ Real.sqrt p := by
    have hh : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    simpa using Real.sqrt_le_sqrt hh
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [if_pos hg,if_pos hg,hc]
    let a : ℤ := (p:ℤ)+1-Nat.card ((W.minimal R).reduction R).toAffine.Point
    have hh := global_hasse E p 1 hp
    have ha : E.LFunction p = a := by
      rw [htrace]; unfold FearlessRecurrence.localTrace
      rw [if_pos hg,hc]
    rw [pow_one,ha,Complex.norm_intCast] at hh
    have h' : |(a:ℝ)| ≤ 2*Real.sqrt p := by norm_num at hh; exact hh
    have hsq' : (a:ℝ)^2 ≤ 4*(p:ℝ) := by
      have hh' := abs_le.mp h'
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh'.2) (sub_nonneg.mpr hh'.1)]
    obtain ⟨α,β,h1,h2,h3,h4⟩ := roots_of_trace (a:ℝ) p (by positivity) hsq'
    exact ⟨α,β,by change α+β = (a:ℂ); exact_mod_cast h1,by exact_mod_cast h2,h3,h4⟩
  · rw [if_neg hg,if_neg hg]
    split_ifs
    · exact ⟨1,0,by norm_num,by norm_num,by simpa using hsq,by simp⟩
    · exact ⟨-1,0,by norm_num,by norm_num,by simpa using hsq,by simp⟩
    · exact ⟨0,0,by norm_num,by norm_num,by simp,by simp⟩

theorem recurrence_power_sum (u : ℕ → ℂ) (α β : ℂ)
    (h0 : u 0 = 1) (h1 : u 1 = α+β)
    (hr : ∀ k, u (k+2) = (α+β)*u (k+1)-α*β*u k) :
    ∀ k, u (k+2)-α*β*u k = α^(k+2)+β^(k+2) := by
  have h : ∀ k, u (k+1)-β*u k = α^(k+1) := by
    intro k
    induction k with
    | zero => simp [h0,h1]
    | succ k =>
      rw [show k+1+1 = k+2 by omega,hr,pow_succ]
      calc
        _ = α*(u (k+1)-β*u k) := by ring
        _ = _ := by rw [‹u (k+1)-β*u k = α^(k+1)›]; ring
  have h' : ∀ k, u (k+1)-α*u k = β^(k+1) := by
    intro k
    induction k with
    | zero => simp [h0,h1]
    | succ k =>
      rw [show k+1+1 = k+2 by omega,hr,pow_succ]
      calc
        _ = β*(u (k+1)-α*u k) := by ring
        _ = _ := by rw [‹u (k+1)-α*u k = β^(k+1)›]; ring
  intro k
  rw [← h (k+1), ← h' (k+1),hr k]
  ring

theorem sharp_mangoldt (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ‖Mangoldt E (p^k)‖ ≤ 2*Real.log p*(Real.sqrt p)^k := by
  obtain ⟨α,β,hs,hb,ha,hb'⟩ := elliptic_roots E p hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  rcases k with _ | _ | k
  · omega
  · simpa [pow_one] using mangoldt_hasse_prime E p hp
  have h0 : (E.LFunction (p^0):ℂ) = 1 := by
    rw [pow_zero,(GPT62RationalEulerMult.elliptic_euler_mult E).map_one]
    norm_num
  have h1 : (E.LFunction (p^1):ℂ) = α+β := by simpa using hs.symm
  have hr (j : ℕ) : (E.LFunction (p^(j+2)):ℂ) =
      (α+β)*(E.LFunction (p^(j+1)):ℂ)-α*β*(E.LFunction (p^j):ℂ) := by
    rw [hs,hb]
    exact_mod_cast FearlessGlobalRecurrence.global_recurrence E p j hp
  have he := recurrence_power_sum (fun j => (E.LFunction (p^j):ℂ)) α β h0 h1 hr k
  rw [hb] at he
  rw [mangoldt_prime_power E p k hp,he,norm_mul,norm_log_nat p hp]
  calc
    _ ≤ Real.log p * (‖α^(k+2)‖+‖β^(k+2)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hlog
    _ ≤ Real.log p * ((Real.sqrt p)^(k+2)+(Real.sqrt p)^(k+2)) := by
      simp only [norm_pow]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb' _)) hlog
    _ = _ := by ring

#print axioms roots_of_trace
#print axioms elliptic_roots
#print axioms recurrence_power_sum
#print axioms sharp_mangoldt
end Campaign3Inverse
