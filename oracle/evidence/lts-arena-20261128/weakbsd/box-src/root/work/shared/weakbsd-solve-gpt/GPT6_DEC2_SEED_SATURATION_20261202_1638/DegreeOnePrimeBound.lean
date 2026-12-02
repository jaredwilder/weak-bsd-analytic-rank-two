import SixFrobenius
/-! Remove primes of higher relative residue degree from the pole
argument. Uniform O(1) bound for their actual prime-ideal weights,
in an arbitrary finite number-field extension (not necessarily Galois). -/
namespace BSDDegreeOne
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
variable (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L]

def below (q:P L) : P K :=
  ⟨q.asIdeal.under (O K), by letI := q.isPrime; infer_instance,
    Ideal.under_ne_bot _ q.ne_bot⟩

theorem fiber_embedding (p:P K) :
    ∃ f : {q:P L // below K L q=p} → Fin (Module.finrank K L), Function.Injective f := by
  classical
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  let U := IsDedekindDomain.primesOverFinset p.asIdeal (O L)
  have hc : U.card ≤ Module.finrank K L := by
    change (IsDedekindDomain.primesOverFinset p.asIdeal (O L)).card ≤ _
    rw [← Ideal.sum_ramification_inertia (O L) K L p.ne_bot, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have : Q.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot _).mp hQ).1
    have : Q.LiesOver p.asIdeal := ((IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot _).mp hQ).2
    exact Right.one_le_mul (Nat.pos_iff_ne_zero.mpr (IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ p.ne_bot)) (Nat.pos_iff_ne_zero.mpr (Ideal.inertiaDeg'_ne_zero p.asIdeal Q))
  let f : {q:P L // below K L q=p} → U := fun q =>
    ⟨q.val.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (O L)).mpr
      ⟨q.val.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal q.property).symm⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    exact congrArg Subtype.val he
  let e := Fintype.equivFin U
  have hc' : Fintype.card U ≤ Module.finrank K L := by rw [Fintype.card_coe]; exact hc
  refine ⟨fun q => Fin.castLE hc' (e (f q)),?_⟩
  intro x y h
  apply hf
  apply e.injective
  apply Fin.ext
  exact congrArg (fun z : Fin (Module.finrank K L) => z.val) h

def packing (q:P L) : P K × Fin (Module.finrank K L) :=
  (below K L q, (fiber_embedding K L (below K L q)).choose ⟨q,rfl⟩)

theorem packing_injective : Function.Injective (packing K L) := by
  intro q r he
  have h : below K L q=below K L r := congrArg Prod.fst he
  have h₂ : (fiber_embedding K L (below K L q)).choose ⟨q,rfl⟩ =
      (fiber_embedding K L (below K L r)).choose ⟨r,rfl⟩ := congrArg Prod.snd he
  have aux (z:P L) (p:P K) (hz:below K L z=p) :
      (fiber_embedding K L (below K L z)).choose ⟨z,rfl⟩ =
        (fiber_embedding K L p).choose ⟨z,hz⟩ := by subst p; rfl
  have he' : (fiber_embedding K L (below K L q)).choose ⟨q,rfl⟩ =
      (fiber_embedding K L (below K L q)).choose ⟨r,h.symm⟩ := by
    rw [← aux r (below K L q) h.symm]
    exact h₂
  exact congrArg Subtype.val ((fiber_embedding K L (below K L q)).choose_spec he')

def highDegree : Set (P L) := {q | 2≤q.asIdeal.inertiaDeg (O K)}

theorem highDegree_weight (q:highDegree K L) {s:ℝ} (hs:1<s) :
    pw L s q.val ≤ pw K 2 (below K L q.val) := by
  let p:=below K L q.val
  letI : q.val.asIdeal.IsPrime := q.val.isPrime
  letI : q.val.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hn := Ideal.absNorm_pow_inertiaDeg p.asIdeal q.val.asIdeal
  have hp : (1:ℝ)≤absNorm p.asIdeal := by
    exact_mod_cast (show 1≤absNorm p.asIdeal from (by omega : 1≤2).trans (prime_norm_ge_two K p))
  have hd : (2:ℝ)≤q.val.asIdeal.inertiaDeg (O K) := by exact_mod_cast q.property
  unfold pw
  change (absNorm q.val.asIdeal:ℝ)^(-s)≤(absNorm p.asIdeal:ℝ)^(-(2:ℝ))
  rw [←hn,Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hs.le)]

theorem highDegree_ss_uniform_bound {s:ℝ} (hs:1<s) :
    ss L (highDegree K L) s ≤ (Module.finrank K L:ℝ)*ps K 2 := by
  classical
  let n:=Module.finrank K L
  let T:=highDegree K L
  let f:T→P K × Fin n := fun q => packing K L q.val
  have hf:Function.Injective f := (packing_injective K L).comp Subtype.val_injective
  let g : P K × Fin n → ℝ := fun q => pw K 2 q.1
  have hg:Summable g := by
    apply (summable_prod_of_nonneg (fun q => pw_nonneg K 2 q.1)).mpr
    constructor
    · intro p
      exact (hasSum_fintype _).summable
    · simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact (pw_summable K (by norm_num : (1:ℝ)<2)).mul_left _
  have hle := Summable.tsum_le_tsum_of_inj f hf
    (fun q _ => pw_nonneg K 2 q.1)
    (fun q => highDegree_weight K L q hs) (ss_summable L T hs) hg
  rw [hg.tsum_prod] at hle
  simp only [g,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
  rw [(pw_summable K (by norm_num : (1:ℝ)<2)).tsum_mul_left (n:ℝ)] at hle
  exact hle

#print axioms fiber_embedding
#print axioms packing_injective
#print axioms highDegree_weight
#print axioms highDegree_ss_uniform_bound
end
end BSDDegreeOne
