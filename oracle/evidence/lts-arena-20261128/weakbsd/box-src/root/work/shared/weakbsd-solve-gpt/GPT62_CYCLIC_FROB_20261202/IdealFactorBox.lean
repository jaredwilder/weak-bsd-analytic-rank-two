import IdealZetaPrime
/-! Genuine finite prime-factor boxes of integral ideals. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain UniqueFactorizationMonoid
noncomputable section
open scoped Classical
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem count_product (S:Finset (P K)) (a:P K→ℕ) (p:P K) :
    (normalizedFactors (∏ q∈S,q.asIdeal^(a q))).count p.asIdeal =
       ∑ q∈S,if q=p then a q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,normalizedFactors_one,Multiset.count_zero,Finset.sum_empty]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq,Finset.sum_insert hq,
      normalizedFactors_mul (pow_ne_zero _ q.ne_bot)
        (Finset.prod_ne_zero_iff.mpr (fun x _ => pow_ne_zero _ x.ne_bot)),
      Multiset.count_add,normalizedFactors_pow,normalizedFactors_irreducible q.irreducible,
      normalize_eq,Multiset.count_nsmul,Multiset.count_singleton,ih]
    by_cases h:p=q
    · subst q; simp
    · have h' : p.asIdeal≠q.asIdeal := fun e => h (HeightOneSpectrum.ext e)
      simp [h',Ne.symm h]

def boxIdeal (S:Finset (P K)) (a:S→ℕ) : J K :=
  ⟨∏ p:S,p.val.asIdeal^(a p),Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ p.val.ne_bot)⟩

theorem boxIdeal_injective (S:Finset (P K)) :
    Function.Injective (boxIdeal K S) := by
  classical
  intro a b h
  let aa:P K→ℕ := fun p => if hp:p∈S then a ⟨p,hp⟩ else 0
  let bb:P K→ℕ := fun p => if hp:p∈S then b ⟨p,hp⟩ else 0
  have ha : (boxIdeal K S a).val = ∏ p∈S,p.asIdeal^(aa p) := by
    change (∏ p:S,p.val.asIdeal^(a p))=_
    calc
      _ = ∏ p:S,p.val.asIdeal^(aa p.val) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [aa,p.property]
      _ = _ := by simpa only [Finset.attach_eq_univ] using Finset.prod_attach S (fun p:P K => p.asIdeal^(aa p))
  have hb : (boxIdeal K S b).val = ∏ p∈S,p.asIdeal^(bb p) := by
    change (∏ p:S,p.val.asIdeal^(b p))=_
    calc
      _ = ∏ p:S,p.val.asIdeal^(bb p.val) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [bb,p.property]
      _ = _ := by simpa only [Finset.attach_eq_univ] using Finset.prod_attach S (fun p:P K => p.asIdeal^(bb p))
  funext p
  have hh := congrArg (fun I:J K => (normalizedFactors I.val).count p.val.asIdeal) h
  change (normalizedFactors (boxIdeal K S a).val).count p.val.asIdeal =
     (normalizedFactors (boxIdeal K S b).val).count p.val.asIdeal at hh
  rw [ha,hb,count_product,count_product] at hh
  rw [Finset.sum_eq_single p.val,Finset.sum_eq_single p.val] at hh
  · simpa [aa,bb,p.property] using hh
  · intro q hq hne; simp [hne]
  · intro hp; exact (hp p.property).elim
  · intro q hq hne; simp [hne]
  · intro hp; exact (hp p.property).elim

theorem box_weight (S:Finset (P K)) (a:S→ℕ) (s:ℝ) :
    iw K s (boxIdeal K S a)=∏ p:S,pw K s p.val ^ a p := by
  classical
  unfold iw boxIdeal pw
  change ((absNorm (∏ p:S,p.val.asIdeal^(a p)):ℕ):ℝ)^(-s)=_
  rw [map_prod]
  push_cast
  rw [←Real.finsetProd_rpow]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [map_pow,Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),
      mul_comm,Real.rpow_mul (by positivity),Real.rpow_natCast]
  · intro p hp; positivity
end
#print axioms count_product
#print axioms boxIdeal_injective
#print axioms box_weight
end GPT62Cyclic
