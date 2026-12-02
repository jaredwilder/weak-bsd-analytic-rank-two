import CM71TrueSevenPointNorm
import LocalOrientation71
import Mathlib
/-! True O_-71 ideal class order seven, via explicit Hensel lift at 2,
real ideal powers rather than formal polynomial proxies. -/
namespace MorningCM71PrimeSeven
open GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem hroot128 : (118:ZMod 128)^2 - (118:ZMod 128) + 18 = 0 := by
  decide +kernel

def eval128 : CMOrder71 →+* ZMod 128 where
  toFun z := (z.re:ZMod 128)+118*(z.im:ZMod 128)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 128)+118*(((x+y).im:ℤ):ZMod 128) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 128)+118*(((x*y).im:ℤ):ZMod 128) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -((x.im:ZMod 128)*(y.im:ZMod 128))*hroot128

def P2 : Ideal CMOrder71 := Ideal.span {(2:CMOrder71),omega71}

def J128 : Ideal CMOrder71 := RingHom.ker eval128

private theorem pair_in_I : (2:CMOrder71)∈P2 ∧ omega71∈P2 := by
  constructor <;> apply Ideal.subset_span <;> simp

private theorem pow_mono (j:Fin 8) :
  ((2:CMOrder71)^(7-j.val))*omega71^j.val ∈ P2^7 := by
  have h2 : (2:CMOrder71)^(7-j.val)∈P2^(7-j.val) :=
    Ideal.pow_mem_pow pair_in_I.1 _
  have hw : omega71^j.val∈P2^j.val :=
    Ideal.pow_mem_pow pair_in_I.2 _
  have h := Ideal.mul_mem_mul h2 hw
  rw [←pow_add] at h
  have hj: j.val≤7 := by have := j.isLt; omega
  simpa only [Nat.sub_add_cancel hj] using h

private def coef : Fin 8 → ℤ := ![-4,3,-4,2,-3,-4,0,-1]

private theorem bzp :
  omega71+10 = ∑ j:Fin 8,
     (coef j:CMOrder71)*(2:CMOrder71)^(7-j.val)*omega71^j.val := by
  decide +kernel

private theorem plus_mem_P2_pow : omega71+10∈P2^7 := by
  rw [bzp]
  apply Submodule.sum_mem
  intro j hj
  simpa only [mul_assoc] using (P2^7).mul_mem_left (coef j:CMOrder71) (pow_mono j)

private theorem ev128_P2_le_two :
   Ideal.map eval128 P2 ≤ Ideal.span {(2:ZMod 128)} := by
  unfold P2
  rw [Ideal.map_span]
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  obtain ⟨y,hy,rfl⟩:=hx
  rcases hy with h2|hw
  · subst y
    change eval128 (2:CMOrder71)∈Ideal.span {(2:ZMod 128)}
    have he: eval128 (2:CMOrder71)=(2:ZMod 128) := by rfl
    rw [he]
    exact Ideal.mem_span_singleton_self _
  · subst y
    change (118:ZMod 128)∈Ideal.span {(2:ZMod 128)}
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨59,?_⟩
    norm_num

private theorem P2_pow_le_J128 : P2^7 ≤ J128 := by
  have hmap : Ideal.map eval128 (P2^7) ≤ (⊥:Ideal (ZMod 128)) := by
    rw [Ideal.map_pow]
    calc
      (Ideal.map eval128 P2)^7 ≤ (Ideal.span {(2:ZMod 128)})^7 :=
        pow_le_pow_left' ev128_P2_le_two 7
      _ = ⊥ := by
        rw [Ideal.span_singleton_pow]
        have hz : (2:ZMod 128)^7=0 := by decide +kernel
        rw [hz]; simp
  exact (Ideal.map_le_iff_le_comap).mp hmap

private theorem J128_span : J128 = Ideal.span {(128:CMOrder71),omega71-118} := by
  apply le_antisymm
  · intro z hz
    change eval128 z=0 at hz
    change (z.re:ZMod 128)+(118:ZMod 128)*(z.im:ZMod 128)=0 at hz
    have hcast : ((z.re+118*z.im:ℤ):ZMod 128)=0 := by
      push_cast
      exact hz
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    let I : Ideal CMOrder71 := Ideal.span {(128:CMOrder71),omega71-118}
    have h1 : (128:CMOrder71)∈I := Ideal.subset_span (by simp)
    have h2 : omega71-118∈I := Ideal.subset_span (by simp)
    have he : z = (k:CMOrder71)*128 + (z.im:CMOrder71)*(omega71-118) := by
      apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, omega71,
          show (128:CMOrder71).re=128 by rfl, show (128:CMOrder71).im=0 by rfl,
          show (118:CMOrder71).re=118 by rfl,show (118:CMOrder71).im=0 by rfl] <;> omega
    rw [he]
    exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl <;> change eval128 _ = 0 <;> decide +kernel

private theorem conj_factor :
  (omega71+10)*(11-omega71)=(128:CMOrder71) := by decide +kernel

/-- The nonzero prime over 2 satisfies a TRUE seventh-power principal
identity: (2,omega)^7=(omega+10). No class-group assumption. -/
theorem true_CM71_prime2_seventh_power_principal :
  P2^7=Ideal.span {omega71+10} := by
  have h128 : (128:CMOrder71) ∈ P2^7 := by
    convert Ideal.pow_mem_pow pair_in_I.1 7 using 1 <;> norm_num
  have hdiff : omega71-118∈P2^7 := by
    have he: omega71-118 = (omega71+10)-128 := by ring
    rw [he]
    exact (P2^7).sub_mem plus_mem_P2_pow h128
  apply le_antisymm
  · apply le_trans P2_pow_le_J128
    rw [J128_span]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h|h
    · subst z
      have hh := conj_factor
      apply Ideal.mem_span_singleton'.mpr
      exact ⟨11-omega71,by simpa only [mul_comm] using hh⟩
    · subst z
      have hh : omega71-118=(omega71+10)-(128:CMOrder71) := by ring
      rw [hh]
      exact (Ideal.span {omega71+10}).sub_mem
        (Ideal.mem_span_singleton_self _) (by
          apply Ideal.mem_span_singleton'.mpr
          exact ⟨11-omega71,by simpa only [mul_comm] using conj_factor⟩)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr plus_mem_P2_pow

#print axioms true_CM71_prime2_seventh_power_principal
end MorningCM71PrimeSeven
