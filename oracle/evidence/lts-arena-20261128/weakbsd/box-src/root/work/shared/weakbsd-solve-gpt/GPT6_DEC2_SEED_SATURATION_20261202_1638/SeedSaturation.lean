import ActualK31Rank3Obstruction
import Heegner31Residual
import Mathlib
/-! A non-torsion point in a finitely generated group has a maximal
3-power divisor. This is a genuine saturation statement, not an
assumption that a nonzero Heegner point is automatically primitive. -/
namespace BSDSeedSaturation
open scoped BigOperators DirectSum
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
section Generic
variable {A : Type} [AddCommGroup A] [AddGroup.FG A]

theorem exists_integer_detector (P:A)
    (hP : ∀ n:ℕ, 0<n → n • P ≠ 0) :
    ∃ f:A →+ ℤ, f P ≠ 0 := by
  classical
  obtain ⟨r,ι,inst,p,hp,e,⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  letI : Fintype ι := inst
  have hfree : (eqv P).1 ≠ 0 := by
    intro hz
    let N := ∏ i:ι, p i ^ e i
    have hN : 0 < N := by
      exact Finset.prod_pos fun i _ => pow_pos (hp i).pos _
    apply hP N hN
    apply eqv.injective
    rw [map_nsmul,map_zero]
    apply Prod.ext
    · change N • (eqv P).1 = 0
      rw [hz,nsmul_zero]
    · change N • (eqv P).2 = 0
      ext i
      rw [DFinsupp.nsmul_apply]
      change N • (eqv P).2 i = 0
      have hd : p i ^ e i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨k,hk⟩:=hd
      have hzero : (p i ^ e i : ℕ) • (eqv P).2 i = 0 := by
        rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
      rw [hk,mul_nsmul,hzero,nsmul_zero]
  obtain ⟨i,hi⟩ : ∃ i:Fin r,(eqv P).1 i ≠ 0 := by
    by_contra! h
    exact hfree (Finsupp.ext h)
  let f:A →+ ℤ :=
    { toFun := fun x => (eqv x).1 i
      map_zero' := by simp
      map_add' := by intro x y; simp }
  exact ⟨f,hi⟩

theorem not_infinitely_three_divisible (P:A)
    (hP:∀ n:ℕ,0<n → n • P ≠ 0) :
    ∃ k:ℕ, ¬∃ Q:A, (3^k:ℕ) • Q = P := by
  obtain ⟨f,hf⟩ := exists_integer_detector P hP
  refine ⟨(f P).natAbs,?_⟩
  rintro ⟨Q,hQ⟩
  have he := congrArg f hQ
  rw [map_nsmul,nsmul_eq_mul] at he
  have hd : (3 ^ (f P).natAbs:ℤ) ∣ f P := by
    refine ⟨f Q,?_⟩
    exact he.symm
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  norm_num [Int.natAbs_pow] at hd'
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hf) hd'
  exact (not_le_of_gt (Nat.lt_pow_self (by decide : 1 < 3))) hl

/-- Exact maximal 3-power division of a non-torsion point. The primitive
point is still non-torsion. No Euler-system compatibility is inferred. -/
theorem maximal_three_power_division (P:A)
    (hP:∀ n:ℕ,0<n → n • P ≠ 0) :
    ∃ k:ℕ, ∃ Q:A, (3^k:ℕ) • Q=P ∧
      (∀ R:A, 3 • R≠Q) ∧ (∀ n:ℕ,0<n → n • Q≠0) := by
  classical
  have hex := not_infinitely_three_divisible P hP
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have hh := Nat.find_spec hex
    rw [h] at hh
    exact hh ⟨P,by simp⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have he : ∃ Q:A, (3^k:ℕ) • Q=P := by
    by_contra! h
    have hh := Nat.find_min hex (m:=k) (by omega)
    exact hh (fun hQ => by obtain ⟨Q,hQ⟩:=hQ; exact h Q hQ)
  obtain ⟨Q,hQ⟩ := he
  refine ⟨k,Q,hQ,?_,?_⟩
  · intro R hR
    have hh := Nat.find_spec hex
    rw [hk] at hh
    apply hh
    refine ⟨R,?_⟩
    calc
      (3^k.succ:ℕ) • R = (3^k:ℕ) • (3 • R) := by rw [pow_succ,←mul_nsmul,Nat.mul_comm]
      _ = P := by rw [hR,hQ]
  · intro n hn he
    apply hP n hn
    rw [←hQ,←mul_nsmul,Nat.mul_comm,mul_nsmul,he,nsmul_zero]

#print axioms exists_integer_detector
#print axioms not_infinitely_three_divisible
#print axioms maximal_three_power_division
end Generic
end BSDSeedSaturation
