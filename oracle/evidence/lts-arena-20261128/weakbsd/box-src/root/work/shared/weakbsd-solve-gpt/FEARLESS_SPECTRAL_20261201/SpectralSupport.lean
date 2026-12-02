import TreeHarness
/-! Genuine arithmetic nonvanishing support of the elliptic coefficients.
At a good prime, two consecutive coefficients cannot both vanish. -/
namespace FearlessSpectral
open FearlessGlobalRecurrence Polynomial
set_option maxHeartbeats 10000000

theorem no_consecutive_zero (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:good E p hp) (k:ℕ) :
    ¬ (E.LFunction (p^k)=0 ∧ E.LFunction (p^(k+1))=0) := by
  induction k with
  | zero =>
    intro h
    have h1 := (GPT62RationalEulerMult.elliptic_euler_mult E).map_one
    rw [pow_zero,h1] at h
    norm_num at h
  | succ k ih =>
    intro ⟨h1,h2⟩
    have h := global_recurrence E p k hp
    rw [quadratic_eq,if_pos hg] at h
    rw [show k+2=k+1+1 by omega,h2,h1,mul_zero,zero_sub] at h
    have hz : (p:ℤ)*E.LFunction (p^k)=0 := by linarith
    have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
    exact ih ⟨(mul_eq_zero.mp hz).resolve_left hp0,h1⟩

theorem support_unbounded (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:good E p hp) (N:ℕ) :
    ∃ n:ℕ,N<n ∧ E.LFunction n≠0 := by
  have h := no_consecutive_zero E p hp hg N
  by_cases hn : E.LFunction (p^N)=0
  · refine ⟨p^(N+1),?_,fun hz=>h ⟨hn,hz⟩⟩
    exact (Nat.lt_pow_self hp.one_lt (n:=N+1)).trans' (Nat.lt_succ_self N)
  · exact ⟨p^N,Nat.lt_pow_self hp.one_lt,hn⟩

theorem support_infinite (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:good E p hp) : {n:ℕ | E.LFunction n≠0}.Infinite :=
  by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n,hn,hne⟩ := support_unbounded E p hp hg N
    exact ⟨n,hne,hn⟩

theorem polynomial_witness (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:good E p hp) (P:ℝ[X]) (hP:P≠0) :
    ∃ n:ℕ,E.LFunction n≠0 ∧ P.eval (n:ℝ)≠0 := by
  classical
  let S := (P.roots.toFinset).preimage (fun n:ℕ=>(n:ℝ)) Nat.cast_injective.injOn
  obtain ⟨n,hn,hs⟩ := (support_infinite E p hp hg).exists_notMem_finset S
  refine ⟨n,hn,fun hz=>hs ?_⟩
  apply Finset.mem_preimage.mpr
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hP]
  exact hz

#print axioms no_consecutive_zero
#print axioms support_unbounded
#print axioms support_infinite
#print axioms polynomial_witness
end FearlessSpectral
