"""KBK round 1/5 (step 29): replace the false nilpotent-trace step in the Q != top branch of
discr_factorization_le_serre with a trace-mod-l^N argument (idempotent base change to ZMod(l^N)).
Writes TB15_230 (mem_of_liesOver + Basis.ext_elem) and TB15_231 (over_def + repr.injective)."""
import sys

SRC = "TB15_229_fullBSD_Q.lean"
ANCHOR = "theorem discr_factorization_le_serre"

OLD = (
    "obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.1 (show (1 : (NumberField.RingOfIntegers L)) ∈ P ⊔ Q from hPQ ▸ Submodule.mem_top); "
    "exact not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) (p := (Ideal.span {((ℓ : ℤ) ^ (1 + Module.finrank ℚ L))})) _ Q hIQ.symm q hq "
    "(by rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]; intro hdv; "
)
OLD_END = "(dvd_trans (pow_dvd_pow P hcnt) hd)"

H1_A = """
theorem idem_rank_zero_aux {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (hf : IsIdempotentElem f)
    (h0 : Module.finrank R (LinearMap.range f) = 0) (x : M) : f x = 0 := by
  have hs1 : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext (LinearMap.congr_fun hf.eq y)
  haveI : Module.Projective R (LinearMap.range f) := Module.Projective.of_split _ _ hs1
  haveI : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective _ (LinearMap.surjective_rangeRestrict f)
  haveI : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have hc : Fintype.card (Module.Free.ChooseBasisIndex R (LinearMap.range f)) = 0 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]; exact h0
  haveI := Fintype.card_eq_zero_iff.1 hc
  have h1 : (⟨f x, x, rfl⟩ : LinearMap.range f) = 0 := %s
  exact congrArg Subtype.val h1
"""
H1_EXT = "(Module.Free.chooseBasis R (LinearMap.range f)).ext_elem (fun i => isEmptyElim i)"
H1_INJ = "(Module.Free.chooseBasis R (LinearMap.range f)).repr.injective (Finsupp.ext fun i => isEmptyElim i)"

H2 = """
theorem trace_idem_mod_aux {O : Type*} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (ℓ N : ℕ) [hℓ : Fact ℓ.Prime] (hN : Module.finrank ℤ O < ℓ ^ N) (q y : O)
    (hy : q * q - q = ((ℓ : ℤ) ^ N) • y) (hq : ∀ z : O, q ≠ ((ℓ : ℤ) ^ N) • z) :
    ¬ ((ℓ : ℤ) ^ N ∣ Algebra.trace ℤ O q) := by
  intro hdv
  have hN1 : 1 < ℓ ^ N := by
    rcases Nat.lt_or_ge 1 (ℓ ^ N) with h | h
    · exact h
    · exfalso
      have h1 : ℓ ^ N = 1 := le_antisymm h (Nat.one_le_pow _ _ hℓ.out.pos)
      exact hq q (by rw [show ((ℓ : ℤ) ^ N) = 1 by exact_mod_cast h1, one_smul])
  haveI : Fact (1 < ℓ ^ N) := ⟨hN1⟩
  letI : IsLocalRing (ZMod (ℓ ^ N)) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow (p := ℓ) N) (ZMod.ringHom_surjective _)
  have hc0 : (((ℓ : ℤ) ^ N : ℤ) : ZMod (ℓ ^ N)) = 0 := by
    rw [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have key : ∀ x : O, q * (q * x) = q * x + ((ℓ : ℤ) ^ N) • (y * x) := fun x => by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 hy, add_mul, smul_mul_assoc]; abel
  have hidem : IsIdempotentElem ((LinearMap.mulLeft ℤ q).baseChange (ZMod (ℓ ^ N))) := by
    unfold IsIdempotentElem
    refine LinearMap.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x =>
      rw [Module.End.mul_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, key x, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul, zsmul_eq_mul, hc0, zero_mul, TensorProduct.zero_tmul, add_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have htr' : LinearMap.trace (ZMod (ℓ ^ N)) (ZMod (ℓ ^ N) ⊗[ℤ] O)
      ((LinearMap.mulLeft ℤ q).baseChange (ZMod (ℓ ^ N))) =
      ((Algebra.trace ℤ O q : ℤ) : ZMod (ℓ ^ N)) := by
    rw [LinearMap.trace_baseChange, eq_intCast, Algebra.trace_apply]; rfl
  have hr := htr'.symm.trans (trace_idem_local_aux _ hidem)
  obtain ⟨k, hk⟩ := hdv
  rw [hk, Int.cast_mul, hc0, zero_mul] at hr
  have hle : Module.finrank (ZMod (ℓ ^ N))
      (LinearMap.range ((LinearMap.mulLeft ℤ q).baseChange (ZMod (ℓ ^ N)))) ≤
      Module.finrank ℤ O :=
    (Submodule.finrank_le _).trans_eq Module.finrank_baseChange
  have hr0 : Module.finrank (ZMod (ℓ ^ N))
      (LinearMap.range ((LinearMap.mulLeft ℤ q).baseChange (ZMod (ℓ ^ N)))) = 0 :=
    Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff (ZMod (ℓ ^ N)) (ℓ ^ N) _).1 hr.symm)
      (lt_of_le_of_lt hle hN)
  have h1 := idem_rank_zero_aux _ hidem hr0 ((1 : ZMod (ℓ ^ N)) ⊗ₜ[ℤ] (1 : O))
  rw [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, mul_one] at h1
  have hdvd : ∀ i, (ℓ : ℤ) ^ N ∣ (Module.Free.chooseBasis ℤ O).repr q i := by
    intro i
    have h2 := congrArg (fun t => (Algebra.TensorProduct.basis (ZMod (ℓ ^ N))
      (Module.Free.chooseBasis ℤ O)).repr t i) h1
    simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, eq_intCast] at h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
    simpa using h3
  refine hq (∑ i, ((Module.Free.chooseBasis ℤ O).repr q i / (ℓ : ℤ) ^ N) •
    (Module.Free.chooseBasis ℤ O) i) ?_
  rw [Finset.smul_sum]
  conv_lhs => rw [← (Module.Free.chooseBasis ℤ O).sum_repr q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Int.mul_ediv_cancel' (hdvd i)]

theorem coprime_elem_aux {O : Type*} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (ℓ N : ℕ) [Fact ℓ.Prime] (hN : Module.finrank ℤ O < ℓ ^ N) (hN0 : 0 < N)
    (P Q : Ideal O) [hP : P.IsPrime] (c : ℕ) (hℓP : algebraMap ℤ O (ℓ : ℤ) ∈ P)
    (hIQ : Ideal.map (algebraMap ℤ O) (Ideal.span {((ℓ : ℤ) ^ N)}) = P ^ c * Q)
    (hPQ : P ⊔ Q = ⊤) : ∃ q ∈ Q, ¬ ((ℓ : ℤ) ^ N ∣ Algebra.trace ℤ O q) := by
  obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.1
    (show (1 : O) ∈ P ^ c ⊔ Q from (Ideal.pow_sup_eq_top (n := c) hPQ) ▸ Submodule.mem_top)
  refine ⟨q, hq, ?_⟩
  have hqa : q * a ∈ P ^ c * Q := by rw [mul_comm]; exact Ideal.mul_mem_mul ha hq
  rw [← hIQ, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hqa
  obtain ⟨w, hw⟩ := hqa
  have hy : q * q - q = ((ℓ : ℤ) ^ N) • (-w) := by
    have h1 : q - 1 = -a := by rw [← haq]; ring
    rw [show q * q - q = q * (q - 1) by ring, h1, mul_neg, ← hw, smul_neg, zsmul_eq_mul,
      eq_intCast]
    ring
  have hq' : ∀ z : O, q ≠ ((ℓ : ℤ) ^ N) • z := by
    intro z hz
    have hℓP' : (ℓ : O) ∈ P := by simpa using hℓP
    have hqP : q ∈ P := by
      rw [hz, zsmul_eq_mul]
      exact Ideal.mul_mem_right _ _ (by rw [Int.cast_pow, Int.cast_natCast]; exact Ideal.pow_mem_of_mem _ hℓP' _ hN0)
    have hIP : P ^ c * Q ≤ P := by
      rw [← hIQ, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
      show algebraMap ℤ O ((ℓ : ℤ) ^ N) ∈ P
      rw [map_pow]; exact Ideal.pow_mem_of_mem _ hℓP _ hN0
    rcases (Ideal.IsPrime.mul_le hP).1 hIP with h | h
    · exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (haq ▸ P.add_mem (h ha) hqP))
    · exact hP.ne_top (by rw [← hPQ, sup_eq_left.2 h])
  exact trace_idem_mod_aux ℓ N hN q (-w) hy hq'

"""

LP_A = "((Ideal.mem_of_liesOver P (Ideal.span {(ℓ : ℤ)}) (ℓ : ℤ)).1 (Ideal.subset_span (Set.mem_singleton _)))"
LP_B = ("(by have h := Ideal.over_def P (Ideal.span {(ℓ : ℤ)}); have h2 : (ℓ : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := "
        "Ideal.subset_span (Set.mem_singleton _); rw [h] at h2; exact h2)")

NEW = ("haveI : Fact ℓ.Prime := ⟨hℓ⟩; obtain ⟨q, hq, htq⟩ := coprime_elem_aux (O := NumberField.RingOfIntegers L) ℓ (1 + Module.finrank ℚ L) "
       "(by rw [NumberField.RingOfIntegers.rank]; exact (Nat.lt_pow_self (n := 1 + Module.finrank ℚ L) hℓ.one_lt).trans' (by omega)) "
       "(by omega) P Q _ %s hIQ hPQ; "
       "exact not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) (p := (Ideal.span {((ℓ : ℤ) ^ (1 + Module.finrank ℚ L))})) _ Q hIQ.symm q hq "
       "(by rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]; exact htq) ")


def build(h1_term: str, lp: str, out: str) -> None:
    src = open(SRC, encoding="utf-8").read()
    i = src.find(OLD)
    assert i >= 0 and src.count(OLD) == 1, "old segment not found exactly once"
    j = src.find(OLD_END, i)
    assert j > i, "old segment end not found"
    src = src[:i] + (NEW % lp) + src[j:]
    k = src.find(ANCHOR)
    assert k >= 0 and src.count(ANCHOR) == 1, "anchor"
    src = src[:k] + (H1_A % h1_term) + H2 + src[k:]
    open(out, "w", encoding="utf-8", newline="\n").write(src)
    print(out, len(src))


if __name__ == "__main__":
    build(H1_EXT, LP_A, "TB15_230_fullBSD_Q.lean")
    build(H1_INJ, LP_B, "TB15_231_fullBSD_Q.lean")
    sys.exit(0)
