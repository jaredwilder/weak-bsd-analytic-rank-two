import SplitArithmetic
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem galois_split (p : P K) (hr : p.asIdeal.ramificationIdxIn (O L) = 1)
    (hf : p.asIdeal.inertiaDegIn (O L) = 1) :
    p ∈ splitSet K L (Module.finrank K L) := by
  letI : p.asIdeal.IsPrime := p.isPrime
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p.asIdeal (O L) (L ≃ₐ[K] L)
  rw [hr,hf,mul_one,mul_one, IsGalois.card_aut_eq_finrank] at hc
  apply actual_split_mem K L p _ (Module.finrank_pos.ne') hc
  intro q hq
  letI : q.IsPrime := hq.1
  letI : q.LiesOver p.asIdeal := hq.2
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q (L ≃ₐ[K] L),hf]
theorem inertia_degree_prime (p : P K) (d : ℕ) (hd : d.Prime)
    (hdeg : Module.finrank K L = d) (hr : p.asIdeal.ramificationIdxIn (O L) = 1)
    (hn : p ∉ splitSet K L d) : p.asIdeal.inertiaDegIn (O L) = d := by
  letI : p.asIdeal.IsPrime := p.isPrime
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p.asIdeal (O L) (L ≃ₐ[K] L)
  rw [hr,one_mul,IsGalois.card_aut_eq_finrank,hdeg] at hc
  have hdvd : p.asIdeal.inertiaDegIn (O L) ∣ d := ⟨_, hc.symm.trans (mul_comm _ _)⟩
  rcases hd.eq_one_or_self_of_dvd _ hdvd with h | h
  · exact (hn (hdeg ▸ galois_split K L p hr h)).elim
  · exact h
end
#print axioms galois_split
#print axioms inertia_degree_prime
end GPT62Cyclic
