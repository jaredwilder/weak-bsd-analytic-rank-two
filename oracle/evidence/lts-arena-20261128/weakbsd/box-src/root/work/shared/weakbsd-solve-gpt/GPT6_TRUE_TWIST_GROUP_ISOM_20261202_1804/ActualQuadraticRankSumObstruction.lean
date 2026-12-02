import ActualTwistAntiSubgroup
import FearlessTransfer
/-! True distinct rational E2605 and E80755 Mordell–Weil groups
embed together into E2605(K31), with pair-sum kernel annihilated
by 2. This gives a GENUINE unconditional rank SUM inequality over
Q(sqrt(-31)), not just separately injected groups. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

abbrev RA := (E2605.baseChange ℚ).Point
abbrev RB := (E80755.baseChange ℚ).Point
abbrev CK := (E2605.baseChange K31).Point

def combinedRationalTwists : (RA × RB) →+ CK where
  toFun z := emb31 E2605 z.1 + actualRationalTwistAntiHom z.2
  map_zero' := by simp only [Prod.fst_zero,Prod.snd_zero,map_zero,add_zero]
  map_add' x y := by
    change emb31 E2605 (x.1+y.1) + actualRationalTwistAntiHom (x.2+y.2) =
      (emb31 E2605 x.1+actualRationalTwistAntiHom x.2)+
       (emb31 E2605 y.1+actualRationalTwistAntiHom y.2)
    rw [map_add,map_add]
    abel

/-- The arithmetic plus and minus rational twist families intersect
only in 2-torsion. Explicitly, any pair whose field-sum vanishes is
annihilated by 2 in BOTH original rational elliptic groups. -/
theorem true_quadratic_plus_minus_kernel_two_torsion
    (P:RA) (Q:RB) (hsum:emb31 E2605 P + actualRationalTwistAntiHom Q=0) :
    2 • P=0 ∧ 2 • Q=0 := by
  let a:CK:= emb31 E2605 P
  let b:CK:= actualRationalTwistAntiHom Q
  have ha : conjPoint31 E2605 a=a := conjPoint31_emb E2605 P
  have hb : conjPoint31 E2605 b= -b := actualRationalTwistAntiHom_anti Q
  have hminus : a-b=0 := by
    have hh := congrArg (conjPoint31 E2605) hsum
    rw [map_add,ha,hb,map_zero] at hh
    exact hh
  have h2a: 2 • a=0 := by
    rw [two_nsmul]
    calc
      a+a = (a+b)+(a-b) := by abel
      _ = 0 := by rw [hsum,hminus,zero_add]
  have h2b: 2 • b=0 := by
    rw [two_nsmul]
    calc
      b+b = (a+b)-(a-b) := by abel
      _ = 0 := by rw [hsum,hminus,sub_self]
  constructor
  · apply emb31_injective E2605
    rw [map_nsmul,map_zero]
    exact h2a
  · apply actualRationalTwistAntiHom_injective
    rw [map_nsmul,map_zero]
    exact h2b

/-- Actual combined rational twist embedding has kernel contained in
2-torsion. This is the exact universal K31 rank-sum obstruction. -/
theorem combinedRationalTwists_torsion_kernel :
    (combinedRationalTwists.toIntLinearMap).ker ≤
      Submodule.torsion ℤ (RA × RB) := by
  intro x hx
  have hh : emb31 E2605 x.1 + actualRationalTwistAntiHom x.2=0 :=
    LinearMap.mem_ker.mp hx
  obtain ⟨ha,hb⟩ := true_quadratic_plus_minus_kernel_two_torsion x.1 x.2 hh
  apply (Submodule.mem_torsion_iff x).mpr
  refine ⟨⟨(2:ℤ),by norm_num⟩,?_⟩
  change (2:ℤ) • x=0
  apply Prod.ext
  · simpa only [Prod.smul_def, Prod.fst_zero, two_zsmul, two_nsmul] using ha
  · simpa only [Prod.smul_def, Prod.snd_zero, two_zsmul, two_nsmul] using hb

#print axioms combinedRationalTwists
#print axioms true_quadratic_plus_minus_kernel_two_torsion
#print axioms combinedRationalTwists_torsion_kernel
end
end GPT6TrueTwistScale
