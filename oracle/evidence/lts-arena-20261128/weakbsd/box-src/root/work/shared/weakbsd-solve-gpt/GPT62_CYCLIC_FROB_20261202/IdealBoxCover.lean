import IdealFactorBox
/-! Every finite collection of nonzero ideals fits in one finite
prime-exponent box, using actual ideal factorization. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain UniqueFactorizationMonoid
noncomputable section
open scoped Classical
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
def supp (I:J K) : Finset (P K) :=
  (Ideal.hasFiniteMulSupport I.property).toFinset
def expn (I:J K) (p:P K) : ℕ :=
  (Associates.mk p.asIdeal).count (Associates.mk I.val).factors
theorem box_surj_of_support (I:J K) (S:Finset (P K)) (h:supp K I⊆S) :
    boxIdeal K S (fun p => expn K I p.val)=I := by
  apply Subtype.ext
  change (∏ p:S,p.val.asIdeal ^ expn K I p.val) = I.val
  calc
    _ = ∏ p∈S,p.asIdeal ^ expn K I p := by
      simpa only [Finset.attach_eq_univ] using
        (Finset.prod_attach S (fun p:P K => p.asIdeal^expn K I p))
    _ = ∏ᶠ p:P K,p.maxPowDividing I.val := by
      symm
      apply finprod_eq_prod_of_mulSupport_subset
      intro p hp
      apply h
      change p∈(Ideal.hasFiniteMulSupport I.property).toFinset
      exact (Set.Finite.mem_toFinset _).mpr hp
    _ = _ := Ideal.finprod_heightOneSpectrum_factorization I.property
def truncBox (S:Finset (P K)) (N:ℕ) (a:S→Fin N) : J K :=
  boxIdeal K S (fun p => (a p).val)
theorem truncBox_injective (S:Finset (P K)) (N:ℕ) :
    Function.Injective (truncBox K S N) := by
  intro a b h
  have hh := boxIdeal_injective K S h
  funext p
  exact Fin.ext (congrFun hh p)
end
#print axioms box_surj_of_support
#print axioms truncBox_injective
end GPT62Cyclic
