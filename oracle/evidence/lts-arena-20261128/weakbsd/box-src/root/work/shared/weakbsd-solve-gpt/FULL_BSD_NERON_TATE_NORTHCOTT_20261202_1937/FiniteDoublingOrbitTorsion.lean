import TrueEllipticHeightNorthcott
/-! True abstract torsion from finite doubling orbit on a native
abelian group: a repeated 2^i multiple forces nonzero integer
annihilator, with no assumption that the group is torsion-free. -/
namespace FullBSDNorthcott
noncomputable section
set_option maxHeartbeats 1500000
variable {A:Type*} [AddCommGroup A]

private def twice (P:A):A:=P+P

private theorem twice_iterate (P:A)(n:ℕ) :
  ((twice:A→A)^[n]) P = (2^n) • P := by
  induction n with
  | zero => simp [twice]
  | succ n ih =>
      rw [Function.iterate_succ_apply' twice n P]
      change ((twice^[n]) P)+((twice^[n]) P)=(2^(n+1)) • P
      rw [ih,Nat.pow_succ,←add_nsmul]
      congr 1
      omega

theorem true_finite_doubling_orbit_forces_integer_torsion
  (P:A)
  (hf:(Set.range (fun n:ℕ=> ((twice:A→A)^[n]) P)).Finite) :
  ∃k:ℤ,k≠0 ∧ k • P=0 := by
  let rr : Set A := Set.range (fun n:ℕ => ((twice:A→A)^[n]) P)
  letI : Finite {a:A // a∈rr} := hf.to_subtype
  let ff : ℕ → {a:A // a∈rr} := fun n => ⟨((twice:A→A)^[n]) P,⟨n,rfl⟩⟩
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite ff
  have he : (2^i) • P = (2^j) • P := by
    have hh:=congrArg Subtype.val heq
    simpa only [ff,twice_iterate] using hh
  let k:ℤ:=((2^i:ℕ):ℤ)-((2^j:ℕ):ℤ)
  have hk:k≠0 := by
    intro hzero
    have hh:(2:ℕ)^i=2^j := by
      exact_mod_cast sub_eq_zero.mp hzero
    exact hij ((Nat.pow_right_injective (by decide : 2≤2)) hh)
  have hez : (((2^i:ℕ):ℤ) • P) = (((2^j:ℕ):ℤ) • P) := by
    simpa only [natCast_zsmul] using he
  have hz:k • P=0 := by
    change ((((2^i:ℕ):ℤ)-((2^j:ℕ):ℤ)) • P)=0
    rw [sub_zsmul]
    simpa only [sub_eq_add_neg] using (sub_eq_zero.mpr hez)

  exact ⟨k,hk,hz⟩

#print axioms true_finite_doubling_orbit_forces_integer_torsion
end
end FullBSDNorthcott
