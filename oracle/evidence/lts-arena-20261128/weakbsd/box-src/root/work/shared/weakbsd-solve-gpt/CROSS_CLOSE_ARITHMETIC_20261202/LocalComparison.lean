import ArithmeticFrobenius
import DerivedCocycle
import DerivativeOperator
/-! Local finite-singular comparison from the actual Kolyvagin derivative
and actual cocycles, not abstract assumed equality of scalar coordinates.
The reduction homomorphism, Heegner reduction relation and square-Frobenius
identity are explicit arithmetic inputs. -/
namespace CrossCloseArithmetic
open CrossCloseDerived CrossCloseDerivative CrossCloseKummerFp groupCohomology
section Local
variable {G A B:Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
  [AddCommGroup B]
variable (C:AddSubgroup A) (p l:ℕ)
variable (σ φ:G) (P P0:A) (red:A→+ B) (Frob:B→+ B)
variable (inv:∀ g:G,∃ R∈C,p • R=g • derivative σ (l+1) P-derivative σ (l+1) P)

theorem correction_at_inertia (m:ℕ) (hm:l+1=p*m)
    (hcyc:(σ^(l+1)) • P=P)
    (hnorm:CrossCloseDerivative.norm σ (l+1) P=0)
    (hP:P∈C)
    (noTor:∀ x∈C,p • x=0→x=0) :
    correction C p (derivative σ (l+1) P) inv σ=m • P := by
  apply correction_unique C p _ noTor inv
  · exact C.nsmul_mem hP m
  · rw [derivative_cyclic σ (l+1) P hcyc,hnorm,sub_zero,hm,mul_nsmul]
    rw [←mul_nsmul,←mul_nsmul,Nat.mul_comm]

theorem inertia_derived_reduction (m:ℕ) (hm:l+1=p*m)
    (hcyc:(σ^(l+1)) • P=P) (hnorm:CrossCloseDerivative.norm σ (l+1) P=0)
    (hP:P∈C) (noTor:∀ x∈C,p • x=0→x=0)
    (hinertia:∀ x:A,red (σ • x)=red x)
    (Q:A) (hQ:p • Q=derivative σ (l+1) P) :
    red (derivedFun C p (derivative σ (l+1) P) inv Q hQ σ).val =
      -(m • red P) := by
  change red (σ • Q-Q-correction C p (derivative σ (l+1) P) inv σ)=_
  rw [map_sub,map_sub,hinertia,sub_self,zero_sub,
    correction_at_inertia C p l σ P inv m hm hcyc hnorm hP noTor,map_nsmul]

theorem square_frob_kummer_reduction (m:ℕ) (hm:l+1=p*m)
    (hF:∀ x:A,red (φ • x)=Frob (red x))
    (hF2:∀ x:B,Frob (Frob x)= -(l • x))
    (Q0:A) (hQ0:p • Q0=P0) :
    red ((φ^2) • Q0-Q0)= -(m • red P0) := by
  rw [map_sub,pow_two,mul_smul,hF,hF,hF2]
  have h : p • red Q0=red P0 := by rw [←map_nsmul,hQ0]
  calc
    -(l • red Q0)-red Q0 = -((l+1) • red Q0) := by rw [add_nsmul,one_nsmul]; abel
    _ = -(m • (p • red Q0)) := by rw [hm,←mul_nsmul]
    _ = _ := by rw [h]

/-- At the inert prime, reduction of the derived class evaluated on
the inertia generator equals Frobenius applied to reduction of the
ordinary Kummer class on squared Frobenius. No local comparison equality
is postulated: it is a consequence of the explicit derivative identity. -/
theorem local_finite_singular_comparison (m:ℕ) (hm:l+1=p*m)
    (hcyc:(σ^(l+1)) • P=P) (hnorm:CrossCloseDerivative.norm σ (l+1) P=0)
    (hP:P∈C) (noTor:∀ x∈C,p • x=0→x=0)
    (hinertia:∀ x:A,red (σ • x)=red x)
    (hF:∀ x:A,red (φ • x)=Frob (red x))
    (hF2:∀ x:B,Frob (Frob x)= -(l • x))
    (hHeegner:red P=Frob (red P0))
    (Q Q0:A) (hQ:p • Q=derivative σ (l+1) P) (hQ0:p • Q0=P0) :
    red (derivedFun C p (derivative σ (l+1) P) inv Q hQ σ).val =
      Frob (red ((φ^2) • Q0-Q0)) := by
  rw [inertia_derived_reduction C p l σ P red inv m hm hcyc hnorm hP noTor hinertia Q hQ,
    square_frob_kummer_reduction p l φ P0 red Frob m hm hF hF2 Q0 hQ0,
    hHeegner,map_neg,map_nsmul]

/-- If the ordinary seed is fixed by squared Frobenius, the exact
comparison is an identity of reductions of genuine p-torsion values. -/
theorem local_comparison_torsion (m:ℕ) (hm:l+1=p*m)
    (hcyc:(σ^(l+1)) • P=P) (hnorm:CrossCloseDerivative.norm σ (l+1) P=0)
    (hP:P∈C) (noTor:∀ x∈C,p • x=0→x=0)
    (hinertia:∀ x:A,red (σ • x)=red x)
    (hF:∀ x:A,red (φ • x)=Frob (red x))
    (hF2:∀ x:B,Frob (Frob x)= -(l • x))
    (hHeegner:red P=Frob (red P0))
    (Q Q0:A) (hQ:p • Q=derivative σ (l+1) P) (hQ0:p • Q0=P0)
    (hfix:(φ^2) • P0=P0) :
    ∃ T:torsion A p,
      T.val=(φ^2) • Q0-Q0 ∧
      red (derivedFun C p (derivative σ (l+1) P) inv Q hQ σ).val=Frob (red T.val) := by
  let T:torsion A p:=⟨(φ^2) • Q0-Q0,by
    change p • ((φ^2) • Q0-Q0)=0
    rw [nsmul_sub,←action_nsmul,hQ0,hfix,sub_self]⟩
  exact ⟨T,rfl,local_finite_singular_comparison C p l σ φ P P0 red Frob inv
    m hm hcyc hnorm hP noTor hinertia hF hF2 hHeegner Q Q0 hQ hQ0⟩

#print axioms correction_at_inertia
#print axioms inertia_derived_reduction
#print axioms square_frob_kummer_reduction
#print axioms local_finite_singular_comparison
#print axioms local_comparison_torsion
end Local
end CrossCloseArithmetic
