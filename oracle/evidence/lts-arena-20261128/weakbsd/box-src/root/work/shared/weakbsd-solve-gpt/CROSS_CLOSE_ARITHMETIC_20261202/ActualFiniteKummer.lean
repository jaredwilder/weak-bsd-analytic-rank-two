import FiniteKummer
/-! Genuine finite-field Kummer isomorphism at every good inert
l = 11 mod 12, for the reduced congruent-number model, over an
algebraic closure of the finite field. -/
namespace CrossCloseArithmetic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd CrossCloseKummerFp Polynomial
noncomputable section
variable (F:Type) [Field F] [DecidableEq F] (l:ℕ) [Fact l.Prime] [CharP F l]
local instance : ExpChar F l := .prime Fact.out
local instance : Algebra (ZMod l) F := ZMod.algebra F l
variable (b:ZMod l)
abbrev Geo := ((Wl l b).baseChange F).Point
def frob2 : Geo F l b →+ Geo F l b := (frobPoint F l b).comp (frobPoint F l b)

theorem frob2_coordinates (P:fixedEnd (frob2 F l b)) :
    ∀ x y (h:((Wl l b).baseChange F).Nonsingular x y),
      P.val=Point.some x y h → x^(l^2)=x ∧ y^(l^2)=y := by
  intro x y h hp
  have he:=P.property
  change frobPoint F l b (frobPoint F l b P.val)=P.val at he
  rw [hp] at he
  simp only [frobPoint,Point.map_some,Point.some.injEq] at he
  change (x^l)^l=x ∧ (y^l)^l=y at he
  rw [←pow_mul,←pow_mul,←pow_two] at he
  exact he

def rootPoly : F[X] := X^(l^2)-X
theorem rootPoly_ne : rootPoly F l≠0 := by
  have h := (Fact.out:Nat.Prime l).two_le
  intro hz
  have hh:=congrArg (fun P:F[X]=>P.coeff (l^2)) hz
  have hne:l^2≠1 := by nlinarith
  simp [rootPoly,Polynomial.coeff_X_pow,Polynomial.coeff_X,hne,hne.symm] at hh
def finiteRoots : Finset F := (rootPoly F l).roots.toFinset
theorem mem_finiteRoots (x:F) : x∈finiteRoots F l ↔ x^(l^2)=x := by
  rw [finiteRoots,Multiset.mem_toFinset,Polynomial.mem_roots (rootPoly_ne F l)]
  simp [Polynomial.IsRoot,rootPoly,sub_eq_zero]

def fixedCode (P:fixedEnd (frob2 F l b)) :
    Option (↥(finiteRoots F l) × ↥(finiteRoots F l)) :=
  match hP:P.val with
  | .zero => none
  | .some x y h =>
    let he:=frob2_coordinates F l b P x y h hP
    some (⟨x,(mem_finiteRoots F l x).mpr he.1⟩,
      ⟨y,(mem_finiteRoots F l y).mpr he.2⟩)

theorem fixedCode_injective : Function.Injective (fixedCode F l b) := by
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
  cases P <;> cases Q
  · rfl
  · change none=some _ at he
    contradiction
  · change some _=none at he
    contradiction
  · rename_i x y h u v h'
    have hh := Option.some.inj he
    have hx:x=u:=congrArg (fun p:↥(finiteRoots F l)×↥(finiteRoots F l)=>p.1.val) hh
    have hy:y=v:=congrArg (fun p:↥(finiteRoots F l)×↥(finiteRoots F l)=>p.2.val) hh
    subst u; subst v; rfl

theorem finite_fixed : Finite (fixedEnd (frob2 F l b)) :=
  Finite.of_injective _ (fixedCode_injective F l b)

theorem geo_three_divisible [IsAlgClosed F] (hl:l%12=11) (hb:b≠0) :
    ∀ P:Geo F l b,∃ Q:Geo F l b,3 • Q=P := by
  haveI : NeZero (2:F) := ⟨by
    intro hz
    have hd:l∣2 := (CharP.cast_eq_zero_iff F l 2).mp hz
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega⟩
  have hc : (Wl l b).baseChange F=(curve (algebraMap (ZMod l) F b)).toAffine := by
    ext <;> simp [Wl,curve,WeierstrassCurve.baseChange]
  have hb' : algebraMap (ZMod l) F b≠0 := by
    intro h
    apply hb
    apply (algebraMap (ZMod l) F).injective
    simpa using h
  change ∀ P:((Wl l b).baseChange F).Point,∃ Q:((Wl l b).baseChange F).Point,3 • Q=P
  rw [hc]
  exact CrossCloseFiniteTripling.congruent_triple_surjective _ hb'

def actualFiniteKummer [IsAlgClosed F] (hl:l%12=11) (hb:b≠0) :
    (fixedEnd (frob2 F l b) ⧸ (nsmulAddMonoidHom (α:=fixedEnd (frob2 F l b)) 3).range) →+
      torsion (Geo F l b) 3 :=
  finiteKummer (frob2 F l b) 3 (geo_three_divisible F l b hl hb)
    (frobPoint_squared_on_three F l hl b hb)

theorem actualFiniteKummer_bijective [IsAlgClosed F] (hl:l%12=11) (hb:b≠0) :
    Function.Bijective (actualFiniteKummer F l b hl hb) := by
  letI : Finite (fixedEnd (frob2 F l b)) := finite_fixed F l b
  exact finiteKummer_bijective _ _ _ _

def actualFiniteKummerEquiv [IsAlgClosed F] (hl:l%12=11) (hb:b≠0) :=
  AddEquiv.ofBijective (actualFiniteKummer F l b hl hb) (actualFiniteKummer_bijective F l b hl hb)

#print axioms frob2_coordinates
#print axioms finite_fixed
#print axioms geo_three_divisible
#print axioms actualFiniteKummer_bijective
#print axioms actualFiniteKummerEquiv
end
end CrossCloseArithmetic
