import DivisionTransfer
import ActualDivisibility
import E2605Descent
/-! Full algebraic-closure divisibility for every positive integer, using the
peer complex uniformization and the finite polynomial specialization theorem.
This removes the actual Kummer division-existence hypothesis at all primes. -/
namespace GPT62Null
open WeierstrassCurve WeierstrassCurve.Affine FearlessGeometry
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
theorem complex_division (n : ℕ) (hn:0<n) (m:ℕ) (hm:m≠0)
    (P:(short (n:ℂ)).toAffine.Point) :
    ∃ Q:(short (n:ℂ)).toAffine.Point, m • Q=P := by
  have h := GPT62Night.actual_complex_divisible n hn m hm
  rw [EC_eq] at h
  exact h P

theorem algclosed_division {k : Type*} [Field k] [CharZero k] [DecidableEq k]
    [IsAlgClosed k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    (n:ℕ) (hn:0<n) (m:ℕ) (hm:m≠0) (P:(short (n:k)).toAffine.Point) :
    ∃ Q:(short (n:k)).toAffine.Point, m • Q=P := by
  let f : k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI : Algebra k ℂ := f.toRingHom.toAlgebra
  let a : k := n
  let A : ℂ := algebraMap k ℂ a
  have ha : a≠0 := by change (n:k) ≠ 0; exact_mod_cast hn.ne'
  have hA : A≠0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr ha
  have he : A=(n:ℂ) := by unfold A a; simp
  let Cc : ℂ × ℂ := (algebraMap k ℂ (coords a P).1,algebraMap k ℂ (coords a P).2)
  have hc : eqn A Cc=0 := by
    change eqn (algebraMap k ℂ a) _ =0
    rw [← eqn_map (algebraMap k ℂ) a (coords a P),coords_eqn,map_zero]
  let T : (short A).toAffine.Point := pack A hA (flag a P) Cc hc
  have hD : ∀ T : (short A).toAffine.Point, ∃ Q:(short A).toAffine.Point, m • Q=T := by
    rw [he]
    exact complex_division n hn m hm
  obtain ⟨Q,hQ⟩ := hD T
  apply multiplication_transfer a ha m P Q
  · rw [hQ]
    exact flag_pack A hA _ _ _
  · rw [hQ]
    have hT : coords A T=Cc := by
      unfold T Cc
      cases P with
      | zero => simp [flag,coords,pack]
      | some x y h => exact coords_pack_false A hA _ _
    exact hT

open CrossCloseE2605 CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_geo_divisible (p:ℕ) (hp:p≠0) (P:Geo) : ∃ Q:Geo,p • Q=P := by
  have he : E.baseChange K = (short ((2605:ℕ):K)).toAffine := by
    ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
      WeierstrassCurve.baseChange,short]
  have h := algclosed_division (k:=K) 2605 (by decide) p hp
  rw [← he] at h
  exact h P
theorem actual_fixed_divisible (p:ℕ) (hp:p≠0) (P:fixed G Geo) : ∃ Q:Geo,p • Q=P.val :=
  actual_geo_divisible p hp P.val
theorem actual_descent_all_primes (p:ℕ) [Fact p.Prime] (U P:Type)
    [AddCommGroup U] [Module (ZMod p) U]
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod p) (H G Geo p) U P,
        ∀ x, rationalKummer E p (actual_fixed_divisible p (Fact.out : p.Prime).ne_zero) x ∈ D.S) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  exact weakBSD_of_actual_descent p U P
    (actual_fixed_divisible p (Fact.out : p.Prime).ne_zero) hsystem
end
#print axioms algclosed_division
#print axioms actual_geo_divisible
#print axioms actual_fixed_divisible
#print axioms actual_descent_all_primes
end GPT62Null
