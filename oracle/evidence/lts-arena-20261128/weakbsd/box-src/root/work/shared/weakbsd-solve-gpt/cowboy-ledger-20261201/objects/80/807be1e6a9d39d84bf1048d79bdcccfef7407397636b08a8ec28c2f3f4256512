import FormalConjectures.Millennium.BSD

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
