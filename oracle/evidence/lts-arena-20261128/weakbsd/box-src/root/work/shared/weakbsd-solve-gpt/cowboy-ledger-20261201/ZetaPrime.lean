import SquareSplit
import Mathlib.NumberTheory.LSeries.PrimesInAP
/-! Remove absolutely summable prime powers >= 2 from zeta's log derivative. -/
namespace CowboySymSquare
open Filter Complex ArithmeticFunction
open scoped Topology
noncomputable def primeVM (n : ℕ) : ℂ := if n.Prime then (vonMangoldt n:ℂ) else 0
noncomputable def nonprimeVM (n : ℕ) : ℂ := if n.Prime then 0 else (vonMangoldt n:ℂ)

theorem nonprimeVM_summable_one : LSeriesSummable nonprimeVM 1 := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have he (n : ℕ) : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n := by
    unfold vonMangoldt.residueClass
    rw [Set.indicator_of_mem]
    exact Subsingleton.elim _ _
  apply Summable.of_norm
  refine h.congr ?_
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n=0
  · subst n; simp
  rw [if_neg hn, he,one_re,Real.rpow_one]
  by_cases hp : n.Prime
  · simp [nonprimeVM,hp]
  · simp [nonprimeVM,hp,Real.norm_of_nonneg vonMangoldt_nonneg]

theorem nonprimeVM_bound (s : ℂ) (hs : 1 ≤ s.re) :
    ‖LSeries nonprimeVM s‖ ≤ ∑' n, ‖LSeries.term nonprimeVM 1 n‖ := by
  have h := nonprimeVM_summable_one.of_re_le_re (by simpa using hs)
  exact (norm_tsum_le_tsum_norm h.norm).trans
    (h.norm.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n)
      nonprimeVM_summable_one.norm)

theorem primeVM_summable (s : ℂ) (hs : 1 < s.re) : LSeriesSummable primeVM s := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  apply Summable.of_norm_bounded h.norm
  intro n
  apply LSeries.norm_term_le
  unfold primeVM
  split_ifs <;> simp

theorem zeta_prime_split (s : ℂ) (hs : 1 < s.re) :
    LSeries primeVM s = -logDeriv riemannZeta s - LSeries nonprimeVM s := by
  have h := LSeries_add (primeVM_summable s hs) (nonprimeVM_summable_one.of_re_le_re (by simpa using hs.le))
  have he : primeVM + nonprimeVM = fun n => (vonMangoldt n:ℂ) := by
    funext n; unfold primeVM nonprimeVM
    simp only [Pi.add_apply]
    split_ifs <;> simp
  rw [he,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at h
  simp only [logDeriv]
  rw [neg_div] at h
  exact eq_sub_of_add_eq h.symm

theorem nonprimeVM_zero_residue :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*LSeries nonprimeVM (2*(t:ℂ)-1))
      (𝓝[>] (1:ℝ)) (𝓝 0) := by
  let C := ∑' n, ‖LSeries.term nonprimeVM 1 n‖
  have hc : ContinuousAt (fun t : ℝ => ‖(t:ℂ)-1‖*C) 1 := by fun_prop
  have h : Tendsto (fun t : ℝ => ‖(t:ℂ)-1‖*C) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply nonprimeVM_bound
  have htr : 1 < t := ht
  simp
  linarith

theorem zeta_prime_half_residue :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*LSeries primeVM (2*(t:ℂ)-1))
      (𝓝[>] (1:ℝ)) (𝓝 (1/2:ℂ)) := by
  have h := tate_half_residue.sub nonprimeVM_zero_residue
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htr : 1 < t := ht
  have hs : 1 < (2*(t:ℂ)-1).re := by simp; linarith
  rw [zeta_prime_split _ hs]
  ring

#print axioms nonprimeVM_summable_one
#print axioms nonprimeVM_bound
#print axioms primeVM_summable
#print axioms zeta_prime_split
#print axioms nonprimeVM_zero_residue
#print axioms zeta_prime_half_residue
end CowboySymSquare
