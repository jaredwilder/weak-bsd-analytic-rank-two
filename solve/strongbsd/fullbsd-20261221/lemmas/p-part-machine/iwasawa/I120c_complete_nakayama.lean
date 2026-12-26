import Mathlib

/-! Complete Nakayama: over an I-adically complete ring R, a finite family spanning an I-adically Hausdorff
module M modulo I M spans M. The compact Iwasawa module X = Sel_{p^infty}(E/Q_infty)^dual is m-adically
complete, so X/mX finite makes X finitely generated over Lambda. -/

section Nak
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
  {ι : Type*} [Fintype ι] (g : ι → M)

/-- **approximation step**: if g spans M mod I M, every e in I^n M is sum c_i g_i (c_i in I^n) plus an
element of I^(n+1) M. -/
theorem approx_step (hs : Submodule.span R (Set.range g) ⊔ I • ⊤ = ⊤) (n : ℕ) (e : M)
    (he : e ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ c : ι → R, (∀ i, c i ∈ I ^ n) ∧ e - ∑ i, c i • g i ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  classical
  have hsplit : I ^ n • (⊤ : Submodule R M) =
      I ^ n • Submodule.span R (Set.range g) ⊔ I ^ (n + 1) • (⊤ : Submodule R M) := by
    conv_lhs => rw [← hs]
    rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
  rw [hsplit] at he
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp he
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (I ^ n) g a).mp ha
  refine ⟨fun i => f i, hf, ?_⟩
  rw [← hsum, Finsupp.sum_fintype _ _ (fun i => zero_smul R (g i)), add_sub_cancel_left]
  exact hb


theorem mem_of_smul_top {J : Ideal R} {r : R} (h : r ∈ J • (⊤ : Submodule R R)) : r ∈ J := by
  have : J • (⊤ : Submodule R R) ≤ J := Submodule.smul_le.mpr fun a ha b _ => by
    rw [smul_eq_mul]; exact J.mul_mem_right b ha
  exact this h

theorem smul_top_of_mem {J : Ideal R} {r : R} (h : r ∈ J) : r ∈ J • (⊤ : Submodule R R) := by
  have := Submodule.smul_mem_smul h (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))
  rwa [show r • (1 : R) = r from mul_one r] at this

/-- **complete Nakayama**: over an I-adically precomplete ring R, a finite family spanning an I-adically
Hausdorff module M modulo I M spans M. -/
theorem complete_nakayama [IsPrecomplete I R] [IsHausdorff I M]
    (hs : Submodule.span R (Set.range g) ⊔ I • ⊤ = ⊤) : Submodule.span R (Set.range g) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  choose c hc he' using fun (n : ℕ) (e : {e : M // e ∈ I ^ n • (⊤ : Submodule R M)}) =>
    approx_step I g hs n e.1 e.2
  let seq : (n : ℕ) → {e : M // e ∈ I ^ n • (⊤ : Submodule R M)} := fun n =>
    Nat.rec ⟨x, by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial⟩
      (fun n e => ⟨e.1 - ∑ i, c n e i • g i, he' n e⟩) n
  let coef : ℕ → ι → R := fun n i => c n (seq n) i
  let S : ℕ → ι → R := fun n i => ∑ k ∈ Finset.range n, coef k i
  have hid : ∀ n, x - ∑ i, S n i • g i = (seq n).1 := by
    intro n
    induction n with
    | zero => simp [S, seq]
    | succ n ih =>
      show x - ∑ i, (∑ k ∈ Finset.range (n + 1), coef k i) • g i = (seq n).1 - ∑ i, c n (seq n) i • g i
      rw [← ih]
      simp only [Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, coef]
      abel
  have hcoef : ∀ k i, coef k i ∈ I ^ k := fun k i => hc k (seq k) i
  have hcauchy : ∀ i, ∀ {m n : ℕ}, m ≤ n → S m i ≡ S n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro i m n hmn
    rw [SModEq.sub_mem]
    have : S m i - S n i = -∑ k ∈ Finset.Ico m n, coef k i := by
      simp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [this]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => smul_top_of_mem ?_)
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (hcoef k i)
  choose C hC using fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (hcauchy i)
  have hx : x = ∑ i, C i • g i := by
    rw [← sub_eq_zero]
    apply IsHausdorff.haus (inferInstance : IsHausdorff I M)
    intro n
    rw [SModEq.zero]
    have e : x - ∑ i, C i • g i = (seq n).1 + ∑ i, (S n i - C i) • g i := by
      rw [← hid n]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine Submodule.add_mem _ (seq n).2 (Submodule.sum_mem _ fun i _ => ?_)
    have hm : S n i - C i ∈ I ^ n := mem_of_smul_top ((SModEq.sub_mem).mp (hC i n))
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Nak

#print axioms approx_step
#print axioms complete_nakayama
