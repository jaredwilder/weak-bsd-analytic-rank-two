import KummerFp
/-! Explicit Kolyvagin descent cocycle, not an assumed
inflation-restriction isomorphism. The correction point is uniquely
determined in a stable subgroup with no p-torsion. -/
namespace CrossCloseDerived
open CrossCloseKummerFp groupCohomology
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (C : AddSubgroup A) (p : ℕ) (D : A)
variable (stable : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
variable (noTor : ∀ x ∈ C, p • x = 0 → x = 0)
variable (inv : ∀ g : G, ∃ R ∈ C, p • R = g • D-D)

noncomputable def correction (g : G) : A := (inv g).choose

theorem correction_mem (g : G) : correction C p D inv g ∈ C :=
  (inv g).choose_spec.1

theorem correction_mul (g : G) : p • correction C p D inv g = g • D-D :=
  (inv g).choose_spec.2

include noTor in
theorem correction_unique (g : G) (R : A) (hR : R ∈ C)
    (he : p • R = g • D-D) :
    correction C p D inv g = R := by
  apply sub_eq_zero.mp
  apply noTor _ (C.sub_mem (correction_mem C p D inv g) hR)
  rw [nsmul_sub,correction_mul,he,sub_self]

include stable noTor in
theorem correction_cocycle (g h : G) :
    correction C p D inv (g*h) =
      g • correction C p D inv h + correction C p D inv g := by
  apply correction_unique C p D noTor inv
  · exact C.add_mem (stable g _ (correction_mem C p D inv h))
      (correction_mem C p D inv g)
  · rw [nsmul_add,← action_nsmul,correction_mul,correction_mul,smul_sub,mul_smul]
    abel

include noTor in
theorem correction_fixed_zero (g : G) (hg : g • D = D) :
    correction C p D inv g = 0 := by
  apply correction_unique C p D noTor inv
  · exact C.zero_mem
  · simp [hg]

/-- Given a p-division Q of D, subtract the unique correction in C
from the ordinary coboundary of Q. The result is p-torsion-valued. -/
noncomputable def derivedFun (Q : A) (hQ : p • Q = D) (g : G) : torsion A p :=
  ⟨g • Q-Q-correction C p D inv g,by
    change p • (g • Q-Q-correction C p D inv g)=0
    rw [nsmul_sub,nsmul_sub,← action_nsmul,hQ,correction_mul,sub_self]⟩

include stable noTor in
theorem derived_isCocycle (Q : A) (hQ : p • Q = D) :
    IsCocycle₁ (G:=G) (A:=torsion A p) (derivedFun C p D inv Q hQ) := by
  intro g h
  apply Subtype.ext
  change (g*h) • Q-Q-correction C p D inv (g*h) =
    g • (h • Q-Q-correction C p D inv h) +
      (g • Q-Q-correction C p D inv g)
  rw [correction_cocycle C p D stable noTor inv,mul_smul,smul_sub,smul_sub]
  abel

noncomputable def derivedCocycle (Q : A) (hQ : p • Q = D) :
    cocycles₁ (Rep.ofDistribMulAction (ZMod p) G (torsion A p)) :=
  cocyclesOfIsCocycle₁ (derived_isCocycle C p D stable noTor inv Q hQ)

noncomputable def derivedClass (Q : A) (hQ : p • Q = D) : H G A p :=
  H1π (Rep.ofDistribMulAction (ZMod p) G (torsion A p))
    (derivedCocycle C p D stable noTor inv Q hQ)

include noTor in
/-- At any g fixing D, restriction equals the ordinary Kummer
cocycle of D, because the correction is necessarily zero. -/
theorem derived_restrict_fixed (Q : A) (hQ : p • Q = D) (g : G) (hg : g • D = D) :
    (derivedFun C p D inv Q hQ g).val = g • Q-Q := by
  change g • Q-Q-correction C p D inv g = _
  rw [correction_fixed_zero C p D noTor inv g hg,sub_zero]

/-- Independence of the chosen p-division point in actual H¹. -/
theorem derivedClass_independent (Q R : A) (hQ : p • Q = D) (hR : p • R = D) :
    derivedClass C p D stable noTor inv Q hQ =
      derivedClass C p D stable noTor inv R hR := by
  change H1π _ (derivedCocycle C p D stable noTor inv Q hQ) =
    H1π _ (derivedCocycle C p D stable noTor inv R hR)
  rw [H1π_eq_iff]
  let T : torsion A p := ⟨Q-R,by change p • (Q-R)=0; rw [nsmul_sub,hQ,hR,sub_self]⟩
  have hc : IsCoboundary₁ (G:=G) (A:=torsion A p)
      ((derivedCocycle C p D stable noTor inv Q hQ : G → torsion A p) -
        (derivedCocycle C p D stable noTor inv R hR : G → torsion A p)) := by
    refine ⟨T,fun g => ?_⟩
    apply Subtype.ext
    change g • (Q-R)-(Q-R) =
      (g • Q-Q-correction C p D inv g)-(g • R-R-correction C p D inv g)
    rw [smul_sub]
    abel
  exact (coboundariesOfIsCoboundary₁ (k:=ZMod p) hc).property

#print axioms correction_cocycle
#print axioms derived_isCocycle
#print axioms derivedClass
#print axioms derived_restrict_fixed
#print axioms derivedClass_independent
end CrossCloseDerived
