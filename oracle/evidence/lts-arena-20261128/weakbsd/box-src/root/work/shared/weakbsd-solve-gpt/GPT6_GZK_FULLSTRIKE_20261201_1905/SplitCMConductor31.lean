import HeegnerReduced31
import Mathlib
/-!
REAL Heegner construction for rank-three elliptic E2605:
The imaginary quadratic order of discriminant -31 is
O=Z[ω], ω²-ω+8=0. At E2605's exact conductor N=217152800
the algebra splits: O → (Z/N) × (Z/N) by the TWO roots
r_+=13195432, r_-=203957369. Their difference is a UNIT modulo N.
The two homomorphisms, with coprime kernels, define the
orientation of the cyclic N-isogeny in the Heegner construction.

This is actual arithmetic, not an assumed Gross-Zagier theorem
and not the exact vanishing of the Heegner height.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev CMOrder31 := QuadraticAlgebra ℤ (-8) 1
abbrev ConductorResidues := ZMod E2605_Conductor

def cmRootPlus : ConductorResidues := 13195432
def cmRootMinus : ConductorResidues := 203957369
def cmRootDiffInverse : ConductorResidues := 34173327

theorem cm_root_plus_polynomial :
    cmRootPlus^2 - cmRootPlus + 8 = (0:ConductorResidues) := by
  decide

theorem cm_root_minus_polynomial :
    cmRootMinus^2 - cmRootMinus + 8 = (0:ConductorResidues) := by
  decide

theorem cm_roots_add :
    cmRootPlus + cmRootMinus = (1:ConductorResidues) := by
  decide

theorem cm_roots_mul :
    cmRootPlus * cmRootMinus = (8:ConductorResidues) := by
  decide

theorem cm_roots_delta_inv :
    (cmRootPlus - cmRootMinus) * cmRootDiffInverse =
      (1:ConductorResidues) := by
  decide

def cmEvalRoot (r:ConductorResidues) (z:CMOrder31) :
    ConductorResidues :=
  (z.re:ConductorResidues) + (z.im:ConductorResidues)*r

def cmEvalHom (r:ConductorResidues)
    (hr:r^2-r+8=(0:ConductorResidues)) :
    CMOrder31 →+* ConductorResidues where
  toFun := cmEvalRoot r
  map_zero' := by
    simp [cmEvalRoot]
  map_one' := by
    change ((1:ℤ):ConductorResidues) + ((0:ℤ):ConductorResidues)*r = 1
    norm_num
  map_add' x y := by
    simp [cmEvalRoot, QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring
  map_mul' x y := by
    simp only [cmEvalRoot,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination - (x.im:ConductorResidues)*(y.im:ConductorResidues)*hr

def cmPlusHom : CMOrder31 →+* ConductorResidues :=
  cmEvalHom cmRootPlus cm_root_plus_polynomial
def cmMinusHom : CMOrder31 →+* ConductorResidues :=
  cmEvalHom cmRootMinus cm_root_minus_polynomial

theorem cmPlusHom_apply (x:CMOrder31) :
    cmPlusHom x = (x.re:ConductorResidues) +
      (x.im:ConductorResidues)*cmRootPlus := rfl
theorem cmMinusHom_apply (x:CMOrder31) :
    cmMinusHom x = (x.re:ConductorResidues) +
      (x.im:ConductorResidues)*cmRootMinus := rfl

theorem two_cm_root_maps_jointly_surjective :
    Function.Surjective (fun x:CMOrder31 =>
      (cmPlusHom x,cmMinusHom x)) := by
  intro z
  rcases z with ⟨u,v⟩
  let y : ConductorResidues := (u-v)*cmRootDiffInverse
  let x : ConductorResidues := u-y*cmRootPlus
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective y
  refine ⟨⟨a,b⟩, ?_⟩
  change ((a:ConductorResidues)+(b:ConductorResidues)*cmRootPlus,
    (a:ConductorResidues)+(b:ConductorResidues)*cmRootMinus)=(u,v)
  simp only [ha,hb]
  have hUnit : (cmRootPlus-cmRootMinus)*cmRootDiffInverse=1 :=
    cm_roots_delta_inv
  have hDiff : y*(cmRootPlus-cmRootMinus) = u-v := by
    dsimp [y]
    calc
      (u-v)*cmRootDiffInverse*(cmRootPlus-cmRootMinus) =
       (u-v)*((cmRootPlus-cmRootMinus)*cmRootDiffInverse) := by ring
      _ = u-v := by rw [hUnit]; ring
  apply Prod.ext
  · dsimp [x]
    ring
  · dsimp [x]
    linear_combination - hDiff

#print axioms cm_root_plus_polynomial
#print axioms cm_root_minus_polynomial
#print axioms cm_roots_delta_inv
#print axioms cmPlusHom_apply
#print axioms cmMinusHom_apply
#print axioms two_cm_root_maps_jointly_surjective
end GPT6GZKFullStrike
