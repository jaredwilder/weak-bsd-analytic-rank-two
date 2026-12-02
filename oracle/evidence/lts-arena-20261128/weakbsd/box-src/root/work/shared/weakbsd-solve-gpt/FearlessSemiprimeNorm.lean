import FearlessSemiprimeGauss
namespace FearlessSemiprimeNorm
open Complex ZMod FearlessSemiprimeGauss
set_option maxHeartbeats 10000000

def chi (n : ℕ) (z : ZMod n) : ℤ := jacobiSym (z.val:ℤ) n

theorem chi_int (n : ℕ) [NeZero n] (a : ℤ) :
    chi n (a:ZMod n) = jacobiSym a n := by
  apply jacobiSym.mod_left'
  change ((a:ZMod n).val:ℤ) % (n:ℤ) = a % n
  apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
  simpa using (ZMod.natCast_zmod_val (a:ZMod n))

theorem chi_crt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero p] [NeZero q] [NeZero (p*q)]
    (e : ZMod (p*q) ≃+* (ZMod p × ZMod q)) (z : ZMod (p*q)) :
    chi (p*q) z = quadraticChar (ZMod p) (e z).1 * quadraticChar (ZMod q) (e z).2 := by
  have hz : z = ((z.val:ℤ):ZMod (p*q)) := by simp
  conv_rhs => rw [hz,map_intCast]
  unfold chi
  rw [jacobiSym.mul_right]
  simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym]
  rfl

theorem norm_sum_semiprime (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [NeZero p] [NeZero q] [NeZero (p*q)] (hp4 : p%4=1) (hq4 : q%4=1)
    (hcop : p.Coprime q) (ψ : AddChar (ZMod (p*q)) ℂ) (hψ : ψ.IsPrimitive)
    (a b : ZMod (p*q)) :
    ∑ x : ZMod (p*q), ∑ y : ZMod (p*q), (chi (p*q) (x^2+y^2):ℂ) * ψ (a*x+b*y) =
      (chi (p*q) (a^2+b^2):ℂ)*(p*q:ℕ) := by
  let e := ZMod.chineseRemainder hcop
  let ψp := charLeft e ψ
  let ψq := charRight e ψ
  have hp := left_primitive e ψ hψ
  have hq := right_primitive e ψ hψ
  let F (x y : ZMod p) := (quadraticChar (ZMod p) (x^2+y^2):ℂ) * ψp ((e a).1*x+(e b).1*y)
  let G (x y : ZMod q) := (quadraticChar (ZMod q) (x^2+y^2):ℂ) * ψq ((e a).2*x+(e b).2*y)
  have he (x y : ZMod (p*q)) : (chi (p*q) (x^2+y^2):ℂ)*ψ (a*x+b*y) =
      F (e x).1 (e y).1 * G (e x).2 (e y).2 := by
    rw [chi_crt e, char_split e ψ (a*x+b*y)]
    simp only [map_add,map_mul,map_pow,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,pow_two,Prod.fst_mul,Prod.snd_mul,Int.cast_mul,F,G,ψp,ψq]
    ring
  simp_rw [he]
  have hprod :
      (∑ x : ZMod (p*q), ∑ y : ZMod (p*q), F (e x).1 (e y).1 * G (e x).2 (e y).2) =
      (∑ x : ZMod p, ∑ y : ZMod p, F x y) * (∑ x : ZMod q, ∑ y : ZMod q, G x y) := by
    rw [← e.toEquiv.symm.sum_comp]
    change (∑ x : ZMod p × ZMod q, ∑ y : ZMod (p*q), F (e (e.symm x)).1 (e y).1 * G (e (e.symm x)).2 (e y).2) = _
    simp only [RingEquiv.apply_symm_apply]
    have hinner (x : ZMod p × ZMod q) :
        (∑ y : ZMod (p*q), F x.1 (e y).1 * G x.2 (e y).2) =
        (∑ yp : ZMod p, F x.1 yp) * (∑ yq : ZMod q, G x.2 yq) := by
      rw [← e.toEquiv.symm.sum_comp]
      change (∑ y : ZMod p × ZMod q, F x.1 (e (e.symm y)).1 * G x.2 (e (e.symm y)).2) = _
      simp only [RingEquiv.apply_symm_apply]
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  rw [hprod]
  dsimp only [F,G]
  rw [norm_sum_primitive p hp4 ψp hp, norm_sum_primitive q hq4 ψq hq,chi_crt e]
  simp only [map_add,map_mul,map_pow,Prod.fst_add,Prod.snd_add,pow_two,Prod.fst_mul,Prod.snd_mul,Int.cast_mul,Nat.cast_mul]
  ring

#print axioms chi_int
#print axioms chi_crt
#print axioms norm_sum_semiprime
end FearlessSemiprimeNorm
