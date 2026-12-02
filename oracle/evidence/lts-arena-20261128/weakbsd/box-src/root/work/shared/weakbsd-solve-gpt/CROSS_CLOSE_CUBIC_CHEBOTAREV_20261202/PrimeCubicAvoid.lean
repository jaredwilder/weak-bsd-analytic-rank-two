import DegreeOnePrimeBound
import DoubleInert
/-! Genuine arithmetic non-Chebotarev prescribed cubic kernel prime selection.
There are infinitely many degree-one primes of an arbitrary intermediate
number field L/K whose residue degree in a cyclic cubic N/L is three. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable (K L N : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra K L] [Algebra L N] [FiniteDimensional K L]
  [FiniteDimensional L N] [IsGalois L N]

def goodCubicPrime : Set (P L) :=
  {q | q.asIdeal.inertiaDeg (O K) = 1 ∧
       q.asIdeal.ramificationIdxIn (O N) = 1 ∧
       q.asIdeal.inertiaDegIn (O N) = 3}

theorem one_cubic_avoidance :
    ¬ ({q : P L | q ∉ splitSet L N 3 ∧ q ∉ highDegree K L}).Finite := by
  intro hf
  let V : Set (P L) := {q | q ∉ splitSet L N 3 ∧ q ∉ highDegree K L}
  let C : ℝ := (Nat.card V : ℝ) + (Module.finrank K L : ℝ) * ps K 2
  have hbound (s:ℝ) (hs:1<s) :
      ps L s ≤ ps N s / 3 + C := by
    have hc := ss_cover L (splitSet L N 3) (highDegree K L) V
      (fun q => by
        by_cases h : q ∈ splitSet L N 3
        · exact Or.inl h
        by_cases h' : q ∈ highDegree K L
        · exact Or.inr (Or.inl h')
        exact Or.inr (Or.inr ⟨h,h'⟩)) hs
    have hsplit := split_packing L N 3 hs
    have hdeg := highDegree_ss_uniform_bound K L hs
    have hV := finite_ss_bound L V hf hs
    norm_num at hsplit
    change ps L s ≤ ps N s / 3 +
      ((Nat.card V : ℝ) + (Module.finrank K L:ℝ)*ps K 2)
    linarith
  have hlim0 : Tendsto (fun s:ℝ => C / logScale s)
      (𝓝[>]1) (𝓝 0) := tendsto_const_nhds.div_atTop logScale_tendsto
  have hlim := ((prime_ratio_tendsto N).div_const 3).add hlim0
  have hle : (1:ℝ) ≤ (1/3+0) := by
    apply le_of_tendsto_of_tendsto (prime_ratio_tendsto L) hlim
    filter_upwards [self_mem_nhdsWithin,logScale_pos_eventually] with s hs hp
    have h := div_le_div_of_nonneg_right (hbound s hs) hp.le
    rw [add_div] at h
    convert h using 1 <;> ring
  norm_num at hle

/-- An actual infinite supply of degree-1 primes over K, inert and
unramified in N/L of degree 3. No selected Frobenius coset is assumed. -/
theorem infinitely_degree_one_cubic_inert
    (hn : Module.finrank L N = 3) :
    ¬ (goodCubicPrime K L N).Finite := by
  intro hf
  apply one_cubic_avoidance K L N
  apply (hf.union (finite_ramified L N)).subset
  intro q hq
  by_cases hr : q.asIdeal.ramificationIdxIn (O N) = 1
  · have hnot : ¬ q ∈ splitSet L N 3 := hq.1
    have hf3 : q.asIdeal.inertiaDegIn (O N) = 3 :=
      inertia_degree_prime L N q 3 (by decide) hn hr hnot
    have hdeg : q.asIdeal.inertiaDeg (O K) = 1 := by
      have hh : ¬ 2 ≤ q.asIdeal.inertiaDeg (O K) := hq.2
      letI : q.asIdeal.IsPrime := q.isPrime
      have hpos := Ideal.inertiaDeg_pos q.asIdeal (O K)
      omega
    exact Or.inl ⟨hdeg,hr,hf3⟩
  · exact Or.inr hr

#print axioms one_cubic_avoidance
#print axioms infinitely_degree_one_cubic_inert
end
end CrossCloseCubic
