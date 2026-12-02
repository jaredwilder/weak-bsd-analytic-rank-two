import PrimeZetaAsymptotic
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra (O K) (O L)]
def splitSet (d : ℕ) : Set (P K) :=
  {p | ∃ e : Fin d → P L, Function.Injective e ∧
       ∀ i, (e i).asIdeal.under (O K) = p.asIdeal ∧
         absNorm (e i).asIdeal = absNorm p.asIdeal}
def ss (T : Set (P K)) (s : ℝ) : ℝ := ∑' p : T, pw K s p.val
theorem ss_summable (T : Set (P K)) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : T => pw K s p.val) :=
  (pw_summable K hs).comp_injective Subtype.val_injective
theorem split_packing (d : ℕ) {s : ℝ} (hs : 1 < s) :
    (d : ℝ) * ss K (splitSet K L d) s ≤ ps L s := by
  classical
  let T := splitSet K L d
  let e : (T × Fin d) → P L := fun x => x.1.property.choose x.2
  have he (x : T × Fin d) :
      (e x).asIdeal.under (O K) = x.1.val.asIdeal ∧
      absNorm (e x).asIdeal = absNorm x.1.val.asIdeal :=
    x.1.property.choose_spec.2 x.2
  have hi : Function.Injective e := by
    intro x y h
    have hxy : x.1 = y.1 := by
      apply Subtype.ext
      apply HeightOneSpectrum.ext
      rw [← (he x).1, ← (he y).1, h]
    cases x with
    | mk x i =>
      cases y with
      | mk y j =>
        change x = y at hxy
        subst y
        exact Prod.ext rfl (x.property.choose_spec.1 h)
  have hw (x : T × Fin d) : pw L s (e x) = pw K s x.1.val := by
    unfold pw
    rw [(he x).2]
  have hsum : Summable (fun x : T × Fin d => pw K s x.1.val) := by
    have h := (pw_summable L hs).comp_injective hi
    exact h.congr hw
  have hle := Summable.tsum_le_tsum_of_inj e hi
    (fun p _ => pw_nonneg L s p) (fun x => (hw x).ge) hsum (pw_summable L hs)
  rw [hsum.tsum_prod] at hle
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  rw [(ss_summable K T hs).tsum_mul_left (d : ℝ)] at hle
  exact hle
end
#print axioms split_packing
end GPT62Cyclic
