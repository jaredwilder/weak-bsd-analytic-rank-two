import E2605AbsoluteDetection
import ResidueLocal
/-! Genuine arithmetic Frobenius elements in the absolute rational Galois group
at actual extended primes detect the original E2605 mod-3 rational Kummer classes. -/
namespace BSDAbsolute
open GPT62Morning GPT62GeneralFrob GPT6HardDescent CrossCloseHardParity
open CrossCloseKrull CrossCloseSah groupCohomology NumberField
open scoped NumberField Pointwise Topology
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

open GPT6HardGZKEigenspace

theorem same_restriction_outside (c d:CH71)
    (hc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hd:LocallyConstantMap H71 VQ71 (evalFun d))
    (g k:GQ71) (hg:g∉H71)
    (he:∀ x:K71AffineField c d, k (x:L71)=g (x:L71)) : k∉H71 := by
  have hn := true_E2605_K71_same_restriction_implies_affine_core c d hc hd g k he
  have hh := rationalAffineCore_le_H H71 c d hn
  intro hk
  apply hg
  have h := H71.mul_mem (H71.inv_mem hh) hk
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using h

theorem outside_w71 (k:GQ71) (hk:k∉H71) : k w71 = -w71 := by
  have hs : k w71 * k w71 = (-71:L71) := by
    rw [← map_mul,w71_sq]
    norm_num
    exact map_ofNat _ _
  have hm : (k w71-w71)*(k w71+w71)=0 := by
    calc
      _ = k w71 * k w71 - w71*w71 := by ring
      _ = 0 := by rw [hs,w71_sq,sub_self]
  rcases mul_eq_zero.mp hm with hm|hm
  · exfalso
    apply hk
    change k ∈ (H71:Set GQ71)
    rw [H71_stabilizer]
    exact MulAction.mem_stabilizer_iff.mpr (sub_eq_zero.mp hm)
  · exact eq_neg_of_add_eq_zero_left hm

def integralW71 : 𝓞 L71 := ⟨w71, by
    refine ⟨Polynomial.X^2+Polynomial.C (71:ℤ),?_,?_⟩
    · exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
    · simp [Polynomial.aeval_def, pow_two,w71_sq]⟩

theorem integralW71_sq : integralW71^2 = (-71:𝓞 L71) := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_pow, map_neg, map_ofNat]
  change w71^2=(-71:L71)
  simpa [pow_two] using w71_sq

theorem nonsquare_of_outside_frob
    (p:ℕ) [Fact p.Prime] (hp:71<p)
    (I:Ideal (𝓞 L71)) [I.IsPrime]
    (hu:I.under ℤ=Ideal.span {(p:ℤ)})
    (k:GQ71) (hk:k∉H71) (hf:IsArithFrobAt ℤ k I) :
    ¬ IsSquare (-71:ZMod p) := by
  have hI0 : I.under ℤ ≠ ⊥ := by
    rw [hu]
    exact Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
  letI : I.IsMaximal := residue_maximal I hI0
  letI := Ideal.Quotient.field I
  letI : CharP (𝓞 L71 ⧸ I) p := residue_charP I p hu
  let t := Ideal.Quotient.mk I integralW71
  have ht2 : t^2=(-71:𝓞 L71 ⧸ I) := by
    dsimp [t]
    rw [←map_pow,integralW71_sq]
    simp only [map_neg, map_ofNat]
  have h71 : (71:𝓞 L71 ⧸ I) ≠ 0 := by
    intro hz
    have hh := (CharP.cast_eq_zero_iff (𝓞 L71 ⧸ I) p 71).mp (by exact hz)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hh)
  have ht0 : t ≠ 0 := by
    intro ht
    rw [ht,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht2
    exact h71 (neg_eq_zero.mp ht2.symm)
  have hkW : k • integralW71 = -integralW71 := by
    apply RingOfIntegers.ext
    exact outside_w71 k hk
  have hf' := residue_frob_power I p hu k hf integralW71
  rw [hkW,map_neg] at hf'
  change -t=t^p at hf'
  rintro ⟨a,ha⟩
  let f : ZMod p →+* (𝓞 L71 ⧸ I) := ZMod.castHom (dvd_refl p) _
  let u := f a
  have hu2 : u^2=t^2 := by
    calc
      _ = f (a*a) := by simp [u,pow_two]
      _ = f (-71) := congrArg f ha.symm
      _ = t^2 := by simpa only [map_neg, map_ofNat] using ht2.symm
  have hup : u^p=u := by
    dsimp [u]
    rw [←map_pow,ZMod.pow_card]
  have hmul : (t-u)*(t+u)=0 := by
    calc
      _ = t^2-u^2 := by ring
      _ = 0 := by rw [hu2,sub_self]
  have hodd : Odd p := (Fact.out:p.Prime).odd_of_ne_two (by omega)
  have htp : t^p=t := by
    rcases mul_eq_zero.mp hmul with h|h
    · rw [sub_eq_zero.mp h,hup]
    · rw [eq_neg_of_add_eq_zero_left h,hodd.neg_pow,hup]
  have htwo : (2:𝓞 L71 ⧸ I) ≠ 0 := by
    intro hz
    have hh := (CharP.cast_eq_zero_iff (𝓞 L71 ⧸ I) p 2).mp (by exact hz)
    exact (not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) hh)
  apply ht0
  have h : (2:𝓞 L71 ⧸ I)*t=0 := by
    have he : -t=t := hf'.trans htp
    calc
      _ = t+t := two_mul t
      _ = -t+t := congrArg (fun z => z+t) he.symm
      _ = 0 := neg_add_cancel t
  exact (mul_eq_zero.mp h).resolve_left htwo

#print axioms same_restriction_outside
#print axioms outside_w71
#print axioms integralW71_sq
#print axioms nonsquare_of_outside_frob
end
end BSDAbsolute
