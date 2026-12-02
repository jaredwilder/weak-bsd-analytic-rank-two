import FormalConjectures.Millennium.BSD
import Mathlib
import GPTMordellWeilAudit

/-! Consolidated research library; original R1 lemmas credited in source. -/
/-! Independent arithmetic growth and parity squeezing. -/
namespace GPTConsolidated
open Complex

theorem growth_rank_le {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S) (hST : S ≤ T)
    (h : (2^r * D) * T = 2^a * (D*S)) : r ≤ a := by
  by_contra hn
  have hp : 2^a < 2^r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : 2^a * (D*S) < 2^r * (D*S) :=
    Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos hD hS)
  have hb : 2^r * (D*S) ≤ (2^r * D)*T := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hST
  omega

theorem growth_rank_eq_iff_stabilization {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S)
    (h : (2^r * D) * T = 2^a * (D*S)) :
    r = a ↔ T = S := by
  constructor
  · intro he
    subst a
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hD)
    simpa [Nat.mul_assoc] using h
  · intro he
    subst T
    have hh : 2^r * (D*S) = 2^a * (D*S) := by simpa [Nat.mul_assoc] using h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hD hS) hh)

theorem parity_squeeze {r a : ℕ}
    (hp : r % 2 = a % 2) (hl : r ≤ a+1) (hu : a ≤ r+1) :
    r = a := by omega

theorem rank_from_parity_jet
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (a : ℕ)
    (ha : analyticOrderAt L 1 = a)
    (hp : Module.finrank ℤ E.Point % 2 = a % 2)
    (hl : Module.finrank ℤ E.Point ≤ a+1)
    (hu : a ≤ Module.finrank ℤ E.Point+1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have he := parity_squeeze hp hl hu
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ha, he]
  rfl

#print axioms growth_rank_le
#print axioms growth_rank_eq_iff_stabilization
#print axioms parity_squeeze
#print axioms rank_from_parity_jet
end GPTConsolidated
/-! Arithmetic certificate for exact rank and several live reduction hypotheses. -/
namespace GPTConsolidated
open Filter
open scoped Topology

theorem finite_rank_zero (A : Type) [AddCommGroup A] [Finite A] :
    Module.rank ℤ A = 0 := by
  rw [Module.rank_eq_zero_iff_isTorsion]
  intro x
  refine ⟨⟨(Nat.card A : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := A)).ne')⟩, ?_⟩
  change (Nat.card A : ℤ) • x = 0
  exact_mod_cast (card_nsmul_eq_zero' (x := x))

theorem finite_quotient_rank_span (A : Type) [AddCommGroup A] (S : Submodule ℤ A)
    [Finite (A ⧸ S)] : Module.rank ℤ A = Module.rank ℤ S := by
  rw [← S.rank_quotient_add_rank, finite_rank_zero (A ⧸ S), zero_add]

theorem finite_cyclic_quotient_rank (A : Type) [AddCommGroup A] (P : A)
    (h : Finite (A ⧸ Submodule.span ℤ ({P} : Set A))) : Module.rank ℤ A ≤ 1 := by
  letI : Finite (A ⧸ Submodule.span ℤ ({P} : Set A)) := h
  rw [finite_quotient_rank_span A (Submodule.span ℤ ({P} : Set A))]
  simpa using (rank_span_le (R := ℤ) ({P} : Set A))

theorem nontorsion_of_finrank_ne_zero (A : Type) [AddCommGroup A]
    (h : Module.finrank ℤ A ≠ 0) : ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0 := by
  by_contra! hno
  apply h
  apply Module.IsTorsion.finrank_eq_zero
  intro x
  obtain ⟨n, hn, hx⟩ := hno x
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hn)⟩, ?_⟩
  change (n : ℤ) • x = 0
  exact_mod_cast hx

theorem no_large_prime_torsion (A : Type) [AddCommGroup A] [Finite A] :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x : A, p • x = 0 → x = 0 := by
  refine ⟨Nat.card A, fun p hp hb x hx ↦ ?_⟩
  have hd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · have := addOrderOf_nsmul_eq_zero x
    simpa [h1] using this
  · have hc := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)
    omega

theorem local_reflection (Λ B : ℂ → ℂ) (ε : ℂ)
    (hr : ∀ z, Λ (2-z) = ε * Λ z) (hb : ∀ z : ℂ, 0 < z.re → Λ z = B z) :
    (fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ ε * B z := by
  have hl : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hu : ∀ᶠ z : ℂ in 𝓝 1, z.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
  filter_upwards [hl, hu] with z h1 h2
  have h3 : 0 < (2-z).re := by simp; linarith
  rw [← hb _ h1, ← hb _ h3, hr]

#print axioms finite_rank_zero
#print axioms finite_quotient_rank_span
#print axioms finite_cyclic_quotient_rank
#print axioms nontorsion_of_finrank_ne_zero
#print axioms no_large_prime_torsion
#print axioms local_reflection
end GPTConsolidated
/-! Rank certificate using a finite quotient and exponential growth comparisons. -/
namespace GPTConsolidated
open Complex

theorem finite_index_basis_rank (A : Type) [AddCommGroup A] (r : ℕ)
    (v : Fin r → A) (hv : LinearIndependent ℤ v)
    (hf : Finite (A ⧸ Submodule.span ℤ (Set.range v))) :
    Module.finrank ℤ A = r := by
  let S := Submodule.span ℤ (Set.range v)
  haveI : Finite (A ⧸ S) := hf
  have hz : Module.rank ℤ (A ⧸ S) = 0 := by
    rw [Module.rank_eq_zero_iff_isTorsion]
    intro x
    refine ⟨⟨(Nat.card (A ⧸ S) : ℤ),
      mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := A ⧸ S)).ne')⟩, ?_⟩
    change (Nat.card (A ⧸ S) : ℤ) • x = 0
    exact_mod_cast (card_nsmul_eq_zero' (x := x))
  have hr : Module.rank ℤ S = r := by
    dsimp [S]
    rw [rank_span hv]
    simpa using (Cardinal.mk_range_eq_of_injective hv.injective)
  have hr' : Module.rank ℤ A = r := by
    rw [← S.rank_quotient_add_rank, hz, zero_add, hr]
  exact Module.finrank_eq_of_rank_eq hr'

theorem finite_index_taylor_certificate
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (r : ℕ) (v : Fin r → E.Point)
    (hv : LinearIndependent ℤ v)
    (hf : Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)))
    (ha : analyticOrderAt L 1 = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ha,
    finite_index_basis_rank E.Point r v hv hf]
  rfl

theorem exponent_le_of_eventual_domination {r a C N : ℕ}
    (h : ∀ n ≥ N, 2^(r*n) ≤ C*2^(a*n)) : r ≤ a := by
  by_contra hn
  have hlt : a+1 ≤ r := by omega
  let n := max N C
  have h1 : 2^(a*n+n) ≤ 2^(r*n) := by
    apply Nat.pow_le_pow_right (by decide)
    simpa [Nat.add_mul] using Nat.mul_le_mul_right n hlt
  rw [pow_add] at h1
  have h2 := h n (le_max_left _ _)
  have hh : 2^n ≤ C := by
    simpa [Nat.mul_comm] using h1.trans h2
  have hc : C ≤ n := le_max_right _ _
  have hn' : n < 2^n := Nat.lt_pow_self (by decide)
  omega

theorem exponent_eq_of_comparable_growth {r a C D N : ℕ}
    (h1 : ∀ n ≥ N, 2^(r*n) ≤ C*2^(a*n))
    (h2 : ∀ n ≥ N, 2^(a*n) ≤ D*2^(r*n)) : r = a :=
  le_antisymm (exponent_le_of_eventual_domination h1)
    (exponent_le_of_eventual_domination h2)

theorem no_parity_only_upper_bound (r : ℕ) :
    ∃ a : ℕ, r % 2 = a % 2 ∧ r+1 < a := by
  exact ⟨r+2, by omega, by omega⟩

#print axioms finite_index_basis_rank
#print axioms finite_index_taylor_certificate
#print axioms exponent_le_of_eventual_domination
#print axioms exponent_eq_of_comparable_growth
#print axioms no_parity_only_upper_bound
end GPTConsolidated

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1 of The Birch and Swinnerton-Dyer (BSD) Conjecture — weakBSD
-- Credit: @carterleffen
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation used in the comments, for an elliptic curve E over ℚ and n : ℕ:
--   D n = #(E(ℚ) / 2ⁿ E(ℚ))      the finite-level descent count of the Mordell-Weil group
--   s n = #Ш(E)[2ⁿ]              the 2ⁿ-torsion of the Tate-Shafarevich group
-- H1: Mordell-Weil. E(ℚ) is finitely generated (a theorem; admitted upstream, so kept as a step).
-- H2: Ш(E)[2^∞] is finite, stated as: s n is finite, nonzero and eventually constant.
-- H3: analytic comparison with no rank in it. There is a meromorphic continuation L of natural
--     order a at s = 1 such that the products D n * s n are nonzero and eventually grow by exactly
--     2 ^ a. Classically D n * s n is the order of the 2ⁿ-Selmer group, so H3 is the statement
--     that the analytic rank is the 2^∞-Selmer corank. That identification is NOT formalised or
--     used here: H3 speaks only about the concrete product.
-- main: generic arithmetic (D (n + 1) = 2 ^ rank * D n eventually, for every finitely generated
--     abelian group) cancels D n and s n and leaves 2 ^ rank = 2 ^ a.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- `2ⁿ⁺¹ A ≤ 2ⁿ A`, for any base `m`. -/
lemma range_nsmul_pow_succ_le {A : Type*} [AddCommGroup A] (m n : ℕ) :
    (nsmulAddMonoidHom (α := A) (m ^ (n + 1))).range ≤
      (nsmulAddMonoidHom (α := A) (m ^ n)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨m • y, ?_⟩
  show m ^ n • m • y = m ^ (n + 1) • y
  rw [pow_succ, mul_smul]

/-- `[A : m A] = [A_tors : m A ∩ A_tors] * m ^ rank A` for a finitely generated abelian group. -/
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

/-- The torsion index is nonzero and bounded by the order of the torsion subgroup. -/
lemma relIndex_torsion_bound {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) :
    H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≠ 0 ∧
      H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≤
        Nat.card (Submodule.torsion ℤ A).toAddSubgroup := by
  have hfin0 : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hfin : Finite (Submodule.torsion ℤ A).toAddSubgroup := hfin0
  have hdvd : H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ∣
      Nat.card (Submodule.torsion ℤ A).toAddSubgroup := AddSubgroup.relIndex_dvd_card _ _
  have hpos : 0 < Nat.card (Submodule.torsion ℤ A).toAddSubgroup := Nat.card_pos
  refine ⟨?_, Nat.le_of_dvd hpos hdvd⟩
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hpos.ne' hdvd

/-- A bounded monotone sequence of natural numbers is eventually constant. -/
lemma eventually_const_of_monotone_of_le (τ : ℕ → ℕ) (hmono : Monotone τ) (B : ℕ)
    (hB : ∀ n, τ n ≤ B) : ∃ N, ∀ n, N ≤ n → τ n = τ N := by
  have hbdd : BddAbove (Set.range τ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty τ) hbdd
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  have hle : τ n ≤ sSup (Set.range τ) := le_csSup hbdd ⟨n, rfl⟩
  exact hle.trans (le_of_eq hN.symm)

/-- **Descent growth for finitely generated abelian groups** (no arithmetic input):
`#(A / 2ⁿ⁺¹ A) = 2 ^ rank A * #(A / 2ⁿ A)` for all sufficiently large `n`. -/
theorem card_quotient_range_nsmul_pow_succ {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ Module.finrank ℤ A * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_of_le
    (fun n ↦ (nsmulAddMonoidHom (α := A) (2 ^ n)).range.relIndex
      (Submodule.torsion ℤ A).toAddSubgroup)
    (monotone_nat_of_le_succ fun n ↦ Nat.le_of_dvd
      (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
      (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 n)))
    (Nat.card (Submodule.torsion ℤ A).toAddSubgroup) (fun n ↦ (relIndex_torsion_bound _).2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := index_range_nsmul_eq (A := A) (2 ^ (n + 1))
  have e2 := index_range_nsmul_eq (A := A) (2 ^ n)
  rw [hN (n + 1) (by omega)] at e1
  rw [hN n hn] at e2
  show (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).range.index =
    2 ^ Module.finrank ℤ A * (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index
  rw [e1, e2]
  ring

theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro h1 h2 h3 E hE
  haveI := h1 E
  obtain ⟨N1, hN1⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N2, hN2⟩ := h2 E
  obtain ⟨L, a, hL, ha, N3, hN3⟩ := h3 E
  have e1 := hN1 (max N1 (max N2 N3)) (le_max_left _ _)
  have e2 := (hN2 (max N1 (max N2 N3)) (le_trans (le_max_left _ _) (le_max_right _ _))).2
  obtain ⟨e3, e4⟩ := hN3 (max N1 (max N2 N3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  beta_reduce at e2 e3 e4
  rw [e1, e2] at e4
  have hpow : 2 ^ Module.finrank ℤ E.Point = 2 ^ a :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero e3) ((mul_assoc _ _ _).symm.trans e4)
  have key : Module.finrank ℤ E.Point = a := Nat.pow_right_injective (le_refl 2) hpow
  subst key
  exact ⟨L, hL, ha⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
/-! Remove eventual stabilization from the descent route; a strict dyadic growth test suffices. -/
namespace GPTConsolidated
theorem sha_step_ge_two {r a D S T : ℕ} (hD : 0 < D) (hra : r < a)
    (h : (2^r * D)*T = 2^a*(D*S)) : 2*S ≤ T := by
  have hp : 2^(r+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := Nat.mul_le_mul_right (D*S) hp
  rw [pow_succ] at hc
  rw [← h] at hc
  have he : (2^r * 2)*(D*S) = (2^r * D)*(2*S) := by ring
  rw [he] at hc
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (by positivity) hD)

theorem sha_growth_lower {r a N : ℕ} (D S : ℕ → ℕ)
    (hra : r < a) (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n)) :
    ∀ k : ℕ, 2^k ≤ S (N+k) := by
  intro k
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (hpos N le_rfl).2
  | succ k ih =>
    have hn : N ≤ N+k := by omega
    have hh := hDS (N+k) hn
    rw [hD (N+k) hn] at hh
    have hk := sha_step_ge_two (hpos (N+k) hn).1 hra hh
    simpa [pow_succ, Nat.add_assoc, Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 ih).trans hk

theorem rank_le_of_monotone_growth {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S) (hST : S ≤ T)
    (h : (2^r * D)*T = 2^a*(D*S)) : r ≤ a := by
  by_contra hn
  have hp : 2^a < 2^r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : 2^a*(D*S) < 2^r*(D*S) :=
    Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos hD hS)
  have hb : 2^r*(D*S) ≤ (2^r*D)*T := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hST
  omega

theorem rank_eq_of_shifted_dyadic_test {r a N : ℕ} (D S : ℕ → ℕ)
    (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n))
    (hmono : S N ≤ S (N+1))
    (hsmall : ∃ k : ℕ, S (N+k) < 2^k) : r = a := by
  have hh := hDS N le_rfl
  rw [hD N le_rfl] at hh
  have hle := rank_le_of_monotone_growth (hpos N le_rfl).1
    (hpos N le_rfl).2 hmono hh
  apply le_antisymm hle
  by_contra hn
  have hra : r < a := by omega
  obtain ⟨k,hk⟩ := hsmall
  exact (not_lt_of_ge (sha_growth_lower D S hra hpos hD hDS k)) hk

theorem dyadic_test_of_bounded {S : ℕ → ℕ} (B N : ℕ)
    (hB : ∀ n ≥ N, S n ≤ B) :
    ∃ k : ℕ, S (N+k) < 2^k := by
  exact ⟨B, (hB _ (by omega)).trans_lt (Nat.lt_pow_self (by decide))⟩

#print axioms sha_step_ge_two
#print axioms sha_growth_lower
#print axioms rank_le_of_monotone_growth
#print axioms rank_eq_of_shifted_dyadic_test
#print axioms dyadic_test_of_bounded
end GPTConsolidated

namespace GPTConsolidated
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- The nonzero finite higher layer bounds the cardinality of the preceding layer. -/
theorem torsion_card_mono_succ (A : Type) [AddCommGroup A] (n : ℕ)
    (h : Nat.card {x : A // (2^(n+1) : ℕ) • x = 0} ≠ 0) :
    Nat.card {x : A // (2^n : ℕ) • x = 0} ≤
      Nat.card {x : A // (2^(n+1) : ℕ) • x = 0} := by
  letI := Nat.finite_of_card_ne_zero h
  let f : {x : A // (2^n : ℕ) • x = 0} →
      {x : A // (2^(n+1) : ℕ) • x = 0} := fun x ↦
    ⟨x.1, by rw [pow_succ', mul_smul, x.2, smul_zero]⟩
  exact Nat.card_le_card_of_injective f (fun x y hxy ↦ Subtype.ext (congrArg (fun z : {x : A // (2^(n+1) : ℕ) • x = 0} ↦ z.1) hxy))

/-- A strictly weaker finite-level growth condition than eventual stabilization. -/
def ShaDyadicTest : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ N : ℕ,
    ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2^(N+k) : ℕ) • x = 0} < 2^k

/-- Original full target, with H2 replaced by the dyadic test. H1 and H3 unchanged. -/
theorem whole_from_dyadic_test (h1 : H1) (h3 : H3) (hsmall : ShaDyadicTest) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := h1 E
  obtain ⟨N1,hN1⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨L,a,hL,ha,N3,hN3⟩ := h3 E
  let D : ℕ → ℕ := fun n ↦ Nat.card (E.Point ⧸
    (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
  let S : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let N := max N1 N3
  have hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n := by
    intro n hn
    have h := (hN3 n (le_trans (le_max_right _ _) hn)).1
    change D n * S n ≠ 0 at h
    exact ⟨Nat.pos_of_ne_zero (fun hz ↦ h (by simp [hz])), Nat.pos_of_ne_zero (fun hz ↦ h (by simp [hz]))⟩
  have hD : ∀ n ≥ N, D (n+1) = 2^Module.finrank ℤ E.Point * D n :=
    fun n hn ↦ hN1 n (le_trans (le_max_left _ _) hn)
  have hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n) :=
    fun n hn ↦ (hN3 n (le_trans (le_max_right _ _) hn)).2
  have hm : S N ≤ S (N+1) :=
    torsion_card_mono_succ E.tateShafarevich N (hpos (N+1) (by omega)).2.ne'
  have he := rank_eq_of_shifted_dyadic_test D S hpos hD hDS hm (hsmall E N)
  exact ⟨L,hL,ha.trans (by rw [he])⟩

#print axioms torsion_card_mono_succ
#print axioms whole_from_dyadic_test
end GPTConsolidated
/-! Parity amplifies a possible rank mismatch into at least quadrupling of Sha layers. -/
namespace GPTConsolidatedParity

theorem sha_step_ge_four {r a D S T : ℕ} (hD : 0 < D) (hra : r+2 ≤ a)
    (h : (2^r * D)*T = 2^a*(D*S)) : 4*S ≤ T := by
  have hp : 2^(r+2) ≤ 2^a := Nat.pow_le_pow_right (by decide) hra
  have hc := Nat.mul_le_mul_right (D*S) hp
  rw [pow_add, show (2:ℕ)^2 = 4 by decide] at hc
  rw [← h] at hc
  have he : (2^r * 4)*(D*S) = (2^r * D)*(4*S) := by ring
  rw [he] at hc
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (by positivity) hD)

theorem sha_growth_lower_four {r a N : ℕ} (D S : ℕ → ℕ)
    (hra : r+2 ≤ a) (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n)) :
    ∀ k : ℕ, 4^k ≤ S (N+k) := by
  intro k
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (hpos N le_rfl).2
  | succ k ih =>
    have hn : N ≤ N+k := by omega
    have hh := hDS (N+k) hn
    rw [hD (N+k) hn] at hh
    have hk := sha_step_ge_four (hpos (N+k) hn).1 hra hh
    simpa [pow_succ, Nat.add_assoc, Nat.mul_comm] using
      (Nat.mul_le_mul_left 4 ih).trans hk

theorem rank_eq_from_parity_growth {r a N : ℕ} (D S : ℕ → ℕ)
    (hr : r ≤ a) (hp : r%2 = a%2)
    (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n))
    (hsmall : ∃ k : ℕ, S (N+k) < 4^k) : r = a := by
  by_contra hn
  have hra : r+2 ≤ a := by omega
  obtain ⟨k,hk⟩ := hsmall
  exact (not_lt_of_ge (sha_growth_lower_four D S hra hpos hD hDS k)) hk

theorem one_dimensional_growth_passes (N : ℕ) :
    ∃ k : ℕ, 2^(N+k) < 4^k := by
  refine ⟨N+1, ?_⟩
  rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem two_dimensional_growth_fails (N k : ℕ) :
    ¬ 4^(N+k) < 4^k := by
  exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounded_growth_passes (S : ℕ → ℕ) (B N : ℕ)
    (hB : ∀ n ≥ N, S n ≤ B) :
    ∃ k : ℕ, S (N+k) < 4^k := by
  exact ⟨B, (hB _ (by omega)).trans_lt (Nat.lt_pow_self (by decide))⟩

#print axioms sha_step_ge_four
#print axioms sha_growth_lower_four
#print axioms rank_eq_from_parity_growth
#print axioms one_dimensional_growth_passes
#print axioms two_dimensional_growth_fails
#print axioms bounded_growth_passes
end GPTConsolidatedParity
/-! An upper bound for every torsion layer from the cardinality of the first layer. -/
namespace GPTConsolidatedTorsion

abbrev Layer (A : Type) [AddCommGroup A] (n : ℕ) :=
  {x : A // (2^n : ℕ) • x = 0}

theorem layer_card_bound (A : Type) [AddCommGroup A]
    [Finite (Layer A 1)] (n : ℕ) :
    Finite (Layer A n) ∧ Nat.card (Layer A n) ≤ (Nat.card (Layer A 1))^n := by
  classical
  induction n with
  | zero =>
    have e : Layer A 0 ≃ Unit := {
      toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun x ↦ Subtype.ext (by simpa using x.2.symm)
      right_inv := fun _ ↦ rfl }
    haveI : Finite (Layer A 0) := Finite.of_equiv Unit e.symm
    exact ⟨inferInstance, by rw [Nat.card_congr e]; simp⟩
  | succ n ih =>
    letI : Finite (Layer A n) := ih.1
    let half (z : A) : A := if h : ∃ w : A, (2:ℕ) • w = z then h.choose else 0
    have hh (x : A) : (2:ℕ) • half (2 • x) = 2 • x := by
      unfold half
      rw [dif_pos (show ∃ w : A, (2:ℕ) • w = 2 • x from ⟨x,rfl⟩)]
      exact (show ∃ w : A, (2:ℕ) • w = 2 • x from ⟨x,rfl⟩).choose_spec
    let f : Layer A (n+1) → Layer A n × Layer A 1 := fun x ↦
      (⟨2 • x.1, by rw [smul_smul, ← pow_succ]; exact x.2⟩,
       ⟨x.1 - half (2 • x.1), by
         rw [pow_one, nsmul_sub, hh, sub_self]⟩)
    have hi : Function.Injective f := by
      intro x y he
      have h1 : (2:ℕ) • x.1 = 2 • y.1 := congrArg (fun p ↦ p.1.1) he
      have h2 : x.1 - half (2 • x.1) = y.1 - half (2 • y.1) :=
        congrArg (fun p ↦ p.2.1) he
      apply Subtype.ext
      rw [h1] at h2
      exact sub_left_inj.mp h2
    haveI : Finite (Layer A (n+1)) := Finite.of_injective f hi
    refine ⟨inferInstance, ?_⟩
    calc Nat.card (Layer A (n+1)) ≤ Nat.card (Layer A n × Layer A 1) :=
          Nat.card_le_card_of_injective f hi
      _ = Nat.card (Layer A n) * Nat.card (Layer A 1) := Nat.card_prod _ _
      _ ≤ (Nat.card (Layer A 1))^(n+1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih.2

theorem small_first_layer_four_test (A : Type) [AddCommGroup A]
    [Finite (Layer A 1)] (h : Nat.card (Layer A 1) ≤ 2) (N : ℕ) :
    ∃ k : ℕ, Nat.card (Layer A (N+k)) < 4^k := by
  refine ⟨N+1, ?_⟩
  apply lt_of_le_of_lt (layer_card_bound A (N+(N+1))).2
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h _)
  rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

#print axioms layer_card_bound
#print axioms small_first_layer_four_test
end GPTConsolidatedTorsion

namespace GPTConsolidated
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

def ArithmeticParity : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    Module.finrank ℤ E.Point % 2 = a % 2

def ShaFourTest : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ N : ℕ,
    ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2^(N+k) : ℕ) • x = 0} < 4^k

/-- Full weak BSD follows from the original R1 hypotheses H1 and H3,
    parity, and a weaker bound allowing one-dimensional 2-primary growth. -/
theorem whole_from_parity_four_test (h1 : H1) (h3 : H3)
    (hp : ArithmeticParity) (hsmall : ShaFourTest) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := h1 E
  obtain ⟨N1,hN1⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨L,a,hL,ha,N3,hN3⟩ := h3 E
  let D : ℕ → ℕ := fun n ↦ Nat.card (E.Point ⧸
    (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
  let S : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let N := max N1 N3
  have hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n := by
    intro n hn
    have h := (hN3 n (le_trans (le_max_right _ _) hn)).1
    change D n * S n ≠ 0 at h
    exact ⟨Nat.pos_of_ne_zero (fun hz ↦ h (by simp [hz])),
      Nat.pos_of_ne_zero (fun hz ↦ h (by simp [hz]))⟩
  have hD : ∀ n ≥ N, D (n+1) = 2^Module.finrank ℤ E.Point * D n :=
    fun n hn ↦ hN1 n (le_trans (le_max_left _ _) hn)
  have hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n) :=
    fun n hn ↦ (hN3 n (le_trans (le_max_right _ _) hn)).2
  have hm : S N ≤ S (N+1) :=
    torsion_card_mono_succ E.tateShafarevich N (hpos (N+1) (by omega)).2.ne'
  have hh := hDS N le_rfl
  rw [hD N le_rfl] at hh
  have hr := rank_le_of_monotone_growth (hpos N le_rfl).1 (hpos N le_rfl).2 hm hh
  have he := GPTConsolidatedParity.rank_eq_from_parity_growth D S hr
    (hp E L a hL ha) hpos hD hDS (hsmall E N)
  exact ⟨L,hL,ha.trans (by rw [he])⟩

/-- Sufficient local first-layer bound for the full-target conditional. -/
theorem whole_from_small_sha_two (h1 : H1) (h3 : H3)
    (hp : ArithmeticParity)
    (hs : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      Finite {x : E.tateShafarevich // (2:ℕ) • x = 0} ∧
        Nat.card {x : E.tateShafarevich // (2:ℕ) • x = 0} ≤ 2) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply whole_from_parity_four_test h1 h3 hp
  intro E hE N
  haveI : Finite (GPTConsolidatedTorsion.Layer E.tateShafarevich 1) := by
    simpa [GPTConsolidatedTorsion.Layer] using (hs E).1
  apply GPTConsolidatedTorsion.small_first_layer_four_test E.tateShafarevich
  simpa [GPTConsolidatedTorsion.Layer] using (hs E).2

#print axioms whole_from_parity_four_test
#print axioms whole_from_small_sha_two
end GPTConsolidated
/-! Exact finite-group leaf and quantitative bound on compatible 2-division towers. -/
namespace GPTConsolidatedFinite

theorem finite_no_infinite_two_divisible (A : Type) [AddCommGroup A] [Finite A]
    (x : A) (hx : (2:ℕ) • x = 0)
    (hd : ∀ j : ℕ, ∃ y : A, (2^j : ℕ) • y = x) : x = 0 := by
  let j := Nat.card A
  obtain ⟨y,hy⟩ := hd j
  have hz : (2^(j+1):ℕ) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx]
  have hdiv : addOrderOf y ∣ 2^(j+1) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  obtain ⟨k,hk,hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hc : addOrderOf y ≤ j := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard y)
  have hk' : k ≤ j := by
    rw [hord] at hc
    have := Nat.lt_pow_self (n := k) (by decide : 1 < 2)
    omega
  have hd' : addOrderOf y ∣ 2^j := by
    rw [hord]
    exact pow_dvd_pow _ hk'
  rw [← hy]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd'

theorem tower_layer_order (A : Type) [AddCommGroup A] (x : ℕ → A)
    (h0 : x 0 ≠ 0) (h2 : (2:ℕ) • x 0 = 0)
    (ht : ∀ n, (2:ℕ) • x (n+1) = x n) :
    ∀ n, addOrderOf (x n) = 2^(n+1) := by
  intro n
  have hpow : (2^n : ℕ) • x n = x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ht, ih]
  have hz : (2^(n+1):ℕ) • x n = 0 := by
    rw [pow_succ', mul_smul, hpow, h2]
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  have hnot : ¬ k ≤ n := by
    intro hk'
    have hdiv : addOrderOf (x n) ∣ 2^n := by
      rw [he]; exact pow_dvd_pow _ hk'
    exact h0 (hpow.symm.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv))
  have hk'' : k = n+1 := by omega
  simpa [hk''] using he

#print axioms finite_no_infinite_two_divisible
#print axioms tower_layer_order
end GPTConsolidatedFinite
/-! One-level descent of the torsion-free Mordell–Weil quotient. -/
namespace GPTConsolidatedDirect

abbrev FreePart (A : Type) [AddCommGroup A] := A ⧸ Submodule.torsion ℤ A

noncomputable def freeDescent (A : Type) [AddCommGroup A] (p : ℕ) :=
  Nat.card (FreePart A ⧸
    (nsmulAddMonoidHom p : FreePart A →+ FreePart A).range)

theorem free_descent_card (A : Type) [AddCommGroup A] [Module.Finite ℤ A]
    (p : ℕ) : freeDescent A p = p ^ Module.finrank ℤ A := by
  unfold freeDescent
  change (nsmulAddMonoidHom (α := FreePart A) p).range.index = _
  rw [AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl _)]

theorem weakBSD_of_direct_descent
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (a : ℕ) (ha : meromorphicOrderAt L 1 = a)
    (hd : freeDescent E.Point 2 = 2^a) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  rw [free_descent_card] at hd
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) hd
  exact ⟨L, hL, ha.trans (by rw [he])⟩

theorem weakBSD_iff_direct_descent
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (a : ℕ) (ha : meromorphicOrderAt L 1 = a) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ freeDescent E.Point 2 = 2^a := by
  constructor
  · rintro ⟨M,hM,hm⟩
    have he := meromorphicOrderAt_congr (hL.unique hM 1)
    rw [ha,hm] at he
    have h : a = Module.finrank ℤ E.Point := by exact_mod_cast he
    rw [free_descent_card, h]
  · exact weakBSD_of_direct_descent E L hL a ha

#print axioms free_descent_card
#print axioms weakBSD_of_direct_descent
#print axioms weakBSD_iff_direct_descent
end GPTConsolidatedDirect
namespace GPTConsolidatedEquiv
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- Assuming the analytic Selmer-growth comparison, weak BSD implies the
    stabilization hypothesis that R1 originally added. -/
theorem stabilization_from_weakBSD (h1 : H1) (h3 : H3)
    (hbsd : type_of% @WeierstrassCurve.Affine.Rat.weakBSD) : H2 := by
  intro E hE
  haveI := h1 E
  obtain ⟨N1,hN1⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨L,a,hL,ha,N3,hN3⟩ := h3 E
  obtain ⟨M,hM,hm⟩ := hbsd E
  have he := meromorphicOrderAt_congr (hL.unique hM 1)
  rw [ha,hm] at he
  have har : a = Module.finrank ℤ E.Point := by exact_mod_cast he
  let D : ℕ → ℕ := fun n ↦ Nat.card (E.Point ⧸
    (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
  let S : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  refine ⟨max N1 N3, fun n hn ↦ ?_⟩
  have hD : D (n+1) = 2^Module.finrank ℤ E.Point * D n :=
    hN1 n (le_trans (le_max_left _ _) hn)
  obtain ⟨hpos,hstep⟩ := hN3 n (le_trans (le_max_right _ _) hn)
  change D n * S n ≠ 0 at hpos
  change D (n+1)*S (n+1) = 2^a*(D n*S n) at hstep
  rw [hD, har, ← Nat.mul_assoc] at hstep
  have hp : 0 < 2^Module.finrank ℤ E.Point * D n :=
    Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (fun hz ↦ hpos (by simp [hz])))
  exact ⟨fun hz ↦ hpos (by simp [S, hz]), Nat.eq_of_mul_eq_mul_left hp hstep⟩

theorem weakBSD_iff_stabilization (h1 : H1) (h3 : H3) :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔ H2 :=
  ⟨stabilization_from_weakBSD h1 h3, fun h2 ↦ main h1 h2 h3⟩

#print axioms stabilization_from_weakBSD
#print axioms weakBSD_iff_stabilization
end GPTConsolidatedEquiv

open Complex
open scoped Topology

namespace GPTWeakBSD
/-- Pointwise Gamma completion and reflection force a zero at the positive mirror of 0. -/
theorem pointwise_completion_forces_zero_two
    (L Λ : ℂ → ℂ) (N ε : ℂ)
    (hN : N ≠ 0)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) : L 2 = 0 := by
  have hz : Λ 0 = 0 := by
    rw [hcomp]
    simp [Gammaℂ_def, Gamma_zero]
  have htwo : Λ 2 = 0 := by simpa [hz] using hreflect 0
  rw [hcomp] at htwo
  have hg : Gammaℂ (2 : ℂ) ≠ 0 := by
    have h := Gammaℂ_add_one (s := (1 : ℂ)) one_ne_zero
    norm_num [Gammaℂ_one] at h
    rw [h]
    exact div_ne_zero (div_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero (exp_ne_zero _) (div_ne_zero hg (by norm_num)))

/-- The arithmetic rank is recovered from the complete central Taylor jet. -/
theorem close_from_jet (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (hlow : ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j L 1 = 0)
    (hne : iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  have ha := hL.1 1
  have ho : analyticOrderAt L 1 = Module.finrank ℤ E.Point :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mpr ⟨hlow, hne⟩
  rw [ha.meromorphicOrderAt_eq, ho]
  rfl
#print axioms pointwise_completion_forces_zero_two
#print axioms close_from_jet
end GPTWeakBSD

/-! No pointwise Gamma-completion can satisfy reflection and a nonzero Dirichlet normalization. -/
open Complex Filter
open scoped Topology
namespace GPTWeakBSD
theorem pointwise_completion_forces_zero_nat
    (L Λ : ℂ → ℂ) (N ε : ℂ)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) (n : ℕ) :
    L (2 + (n : ℂ)) = 0 := by
  have hz : Λ (-(n : ℂ)) = 0 := by
    rw [hcomp]
    simp [Gammaℂ_def, Gamma_neg_nat_eq_zero]
  have hzero : Λ (2 + (n : ℂ)) = 0 := by
    simpa [hz, sub_neg_eq_add] using hreflect (-(n : ℂ))
  rw [hcomp] at hzero
  have hp : 0 < (2 + (n : ℂ)).re := by simp; positivity
  have hg : Gammaℂ (2 + (n : ℂ)) ≠ 0 := by
    rw [Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Gamma_ne_zero_of_re_pos hp)
    intro h
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (ofReal_ne_zero.mpr Real.pi_ne_zero)) ((cpow_eq_zero_iff _ _).mp h).1
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (exp_ne_zero _) (div_ne_zero hg (by norm_num)))

theorem no_pointwise_completion_of_dirichlet
    (a : ℕ → ℂ) (L Λ : ℂ → ℂ) (N ε : ℂ)
    (ha : a 1 ≠ 0) (hsum : LSeries.abscissaOfAbsConv a < ⊤)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) : False := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlim := (LSeries.tendsto_atTop hsum).comp ht
  have hz : (fun n : ℕ ↦ LSeries a (((n : ℝ) + 2 : ℝ) : ℂ)) = fun _ ↦ 0 := by
    funext n
    push_cast
    rw [← hL _ (by simp; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith), add_comm]
    exact pointwise_completion_forces_zero_nat L Λ N ε hcomp hreflect n
  change Tendsto (fun n : ℕ ↦ LSeries a (((n : ℝ) + 2 : ℝ) : ℂ)) atTop (nhds (a 1)) at hlim
  rw [hz] at hlim
  exact ha (tendsto_nhds_unique hlim tendsto_const_nhds)
/-- The actual functional-equation-pair interface used by reduction R2. -/
theorem no_strong_fe_pair_pointwise
    (a : ℕ → ℂ) (L : ℂ → ℂ) (N : ℕ) (P : WeakFEPair ℂ)
    (ha : a 1 ≠ 0) (hsum : LSeries.abscissaOfAbsConv a < ⊤)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hself : P.g = P.f)
    (hcomp : P.Λ = (fun s : ℂ ↦ exp (log (N : ℂ) * (s / 2)) *
        (Gammaℂ s / 2)) * L) : False := by
  apply no_pointwise_completion_of_dirichlet a L P.Λ (N : ℂ) P.ε ha hsum hL
  · intro s
    exact congrFun hcomp s
  · intro s
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hself, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h

/-- A pole-safe formulation: define the uncompleted function by multiplying
    the entire completed function by reciprocal Gamma, not the reverse. -/
theorem inverse_completion_recover_regular
    (L Λ : ℂ → ℂ) (N : ℂ)
    (h : ∀ s, L s = (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹ * Λ s)
    (s : ℂ) (hg : Gammaℂ s ≠ 0) :
    Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s := by
  rw [h s, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (exp_ne_zero _)
    (div_ne_zero hg (by norm_num))), one_mul]

/-- Reciprocal Gamma makes the uncompleted function entire even at the
    exceptional points where the naive pointwise product fails. -/
theorem inverse_completion_entire (Λ : ℂ → ℂ) (N : ℂ)
    (hΛ : Differentiable ℂ Λ) :
    Differentiable ℂ (fun s : ℂ ↦
      (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹ * Λ s) := by
  have he : Differentiable ℂ (fun s : ℂ ↦ exp (-(log N * (s / 2)))) := by fun_prop
  have hg := differentiable_Gammaℂ_inv
  have hform : (fun s : ℂ ↦ (exp (log N * (s / 2)) *
      (Gammaℂ s / 2))⁻¹ * Λ s) =
      fun s : ℂ ↦ exp (-(log N * (s / 2))) * (2 * (Gammaℂ s)⁻¹) * Λ s := by
    funext s
    simp [div_eq_mul_inv, exp_neg, mul_assoc, mul_left_comm, mul_comm]
  rw [hform]
  have hc : Differentiable ℂ (fun _ : ℂ ↦ (2 : ℂ)) := differentiable_const _
  exact (he.mul (hc.mul hg)).mul hΛ

#print axioms pointwise_completion_forces_zero_nat
#print axioms no_pointwise_completion_of_dirichlet
#print axioms no_strong_fe_pair_pointwise
#print axioms inverse_completion_recover_regular
#print axioms inverse_completion_entire
end GPTWeakBSD

namespace GPTConsolidatedDirect

theorem finite_generation_all : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H1 :=
  OMA.solution

def DirectDescentLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ freeDescent E.Point 2 = 2^a

theorem whole_iff_direct_descent_law :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔ DirectDescentLaw := by
  constructor
  · intro h E hE
    haveI := finite_generation_all E
    obtain ⟨L,hL,horder⟩ := h E
    exact ⟨L,Module.finrank ℤ E.Point,hL,horder,free_descent_card E.Point 2⟩
  · intro h E hE
    haveI := finite_generation_all E
    obtain ⟨L,a,hL,ha,hd⟩ := h E
    exact weakBSD_of_direct_descent E L hL a ha hd

#print axioms finite_generation_all
#print axioms whole_iff_direct_descent_law
end GPTConsolidatedDirect
