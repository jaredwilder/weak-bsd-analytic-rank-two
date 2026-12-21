import FormalLocal
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial ArithmeticFunction NumberField
noncomputable section
set_option maxHeartbeats 6000000

variable {K:Type*} [Field K] [NumberField K]
variable (V:HeightOneSpectrum (RingOfIntegers K))

def nq : ℕ := Nat.card (IsLocalRing.ResidueField (BSDLift.Rv V))

theorem nq_norm : nq V=Ideal.absNorm V.asIdeal :=
  Nat.card_congr (residueEquiv V).symm.toEquiv

theorem nq_gt : 1<nq V := by
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : NeZero V.asIdeal := ⟨V.ne_bot⟩
  letI : Field (RingOfIntegers K ⧸ V.asIdeal) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp V.isMaximal)
  rw [nq_norm]
  change 1<Nat.card (RingOfIntegers K ⧸ V.asIdeal)
  exact Finite.one_lt_card

theorem nq_prime_pow : IsPrimePow (nq V) := by
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : NeZero V.asIdeal := ⟨V.ne_bot⟩
  letI : Field (RingOfIntegers K ⧸ V.asIdeal) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp V.isMaximal)
  letI : Fintype (RingOfIntegers K ⧸ V.asIdeal) := Fintype.ofFinite _
  rw [nq_norm]
  change IsPrimePow (Nat.card (RingOfIntegers K ⧸ V.asIdeal))
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

theorem prime_under : ∃ p:ℕ,p.Prime ∧ (p:RingOfIntegers K)∈V.asIdeal := by
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : NeZero V.asIdeal := ⟨V.ne_bot⟩
  let p:=Ideal.absNorm (V.asIdeal.under ℤ)
  have hp:p.Prime := Nat.absNorm_under_prime V.asIdeal
  refine ⟨p,hp,?_⟩
  have he: Ideal.span {(p:ℤ)}=V.asIdeal.under ℤ := Int.ideal_span_absNorm_eq_self _
  have hm:(p:ℤ)∈V.asIdeal.under ℤ := he ▸ Ideal.mem_span_singleton_self _
  change algebraMap ℤ (RingOfIntegers K) (p:ℤ) ∈ V.asIdeal at hm
  simpa only [map_natCast] using hm

theorem prime_under_unique (p q:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hpm:(p:RingOfIntegers K)∈V.asIdeal) (hqm:(q:RingOfIntegers K)∈V.asIdeal) : p=q := by
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : NeZero V.asIdeal := ⟨V.ne_bot⟩
  have hP : (Ideal.span {(p:ℤ)}).IsMaximal := by
    letI : Fact p.Prime := ⟨hp⟩
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (MulEquiv.isField (Field.toIsField (ZMod p)) (Int.quotientSpanNatEquivZMod p).toMulEquiv)
  have hQ : (Ideal.span {(q:ℤ)}).IsMaximal := by
    letI : Fact q.Prime := ⟨hq⟩
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (MulEquiv.isField (Field.toIsField (ZMod q)) (Int.quotientSpanNatEquivZMod q).toMulEquiv)
  have ht:(V.asIdeal.under ℤ)≠⊤ := by
    intro he
    have hm : (1:ℤ)∈V.asIdeal.under ℤ := by rw [he]; simp
    change algebraMap ℤ (RingOfIntegers K) 1 ∈ V.asIdeal at hm
    have hm' : (1:RingOfIntegers K)∈V.asIdeal := by simpa only [map_one] using hm
    exact V.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' isUnit_one)
  have hp' : (Ideal.span {(p:ℤ)})=V.asIdeal.under ℤ :=
    hP.eq_of_le ht ((Ideal.span_singleton_le_iff_mem _).mpr (by change algebraMap ℤ (RingOfIntegers K) (p:ℤ) ∈ V.asIdeal; simpa only [map_natCast] using hpm))
  have hq' : (Ideal.span {(q:ℤ)})=V.asIdeal.under ℤ :=
    hQ.eq_of_le ht ((Ideal.span_singleton_le_iff_mem _).mpr (by change algebraMap ℤ (RingOfIntegers K) (q:ℤ) ∈ V.asIdeal; simpa only [map_natCast] using hqm))
  have hm:(q:ℤ)∈Ideal.span {(p:ℤ)} := by rw [hp',←hq']; exact Ideal.mem_span_singleton_self _
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast (Ideal.mem_span_singleton.mp hm))

theorem norm_prime_support (p:ℕ) (hp:p.Prime) (hpm:(p:RingOfIntegers K)∈V.asIdeal) :
    ∃ k:ℕ,0<k ∧ nq V=p^k := by
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : NeZero V.asIdeal := ⟨V.ne_bot⟩
  have hP : (Ideal.span {(p:ℤ)}).IsMaximal := by
    letI : Fact p.Prime := ⟨hp⟩
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (MulEquiv.isField (Field.toIsField (ZMod p)) (Int.quotientSpanNatEquivZMod p).toMulEquiv)
  have ht:(V.asIdeal.under ℤ)≠⊤ := by
    intro he
    have hm : (1:ℤ)∈V.asIdeal.under ℤ := by rw [he]; simp
    change algebraMap ℤ (RingOfIntegers K) 1 ∈ V.asIdeal at hm
    have hm' : (1:RingOfIntegers K)∈V.asIdeal := by simpa only [map_one] using hm
    exact V.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' isUnit_one)
  have hp' : (Ideal.span {(p:ℤ)})=V.asIdeal.under ℤ :=
    hP.eq_of_le ht ((Ideal.span_singleton_le_iff_mem _).mpr (by change algebraMap ℤ (RingOfIntegers K) (p:ℤ) ∈ V.asIdeal; simpa only [map_natCast] using hpm))
  letI : V.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := ⟨hp'⟩
  have he := Ideal.absNorm_eq_pow_inertiaDeg' V.asIdeal hp
  rw [←nq_norm] at he
  refine ⟨_,?_,he⟩
  by_contra hn
  have hz : (Ideal.span {(p:ℤ)}).inertiaDeg' V.asIdeal=0 := by omega
  rw [hz,pow_zero] at he
  exact (ne_of_gt (nq_gt V)) he

#print axioms nq_norm
#print axioms nq_prime_pow
#print axioms prime_under
#print axioms prime_under_unique
#print axioms norm_prime_support
end
end BSDExcept
