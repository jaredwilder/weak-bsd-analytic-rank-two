import ActualResidualDimension
import FiniteResidualScalar
/-! Transfer the finite GL(2,F3) certificate to the actual Galois action
on E2605[3]. No large-image conjecture is used. -/
namespace GPT62Null
open GL3 CrossCloseKummerFp CrossCloseE2605 CrossCloseElliptic
set_option maxHeartbeats 10000000
abbrev F := ZMod 3
abbrev V2 := F × F

def matrixOf (L : V2 →ₗ[F] V2) : M2 :=
  ⟨(L (1,0)).1,(L (0,1)).1,(L (1,0)).2,(L (0,1)).2⟩
theorem matrixOf_act (L : V2 →ₗ[F] V2) (v:V2) :
    act (matrixOf L) v=L v := by
  have he : v.1 • ((1,0):V2)+v.2 • ((0,1):V2)=v := by
    ext <;> simp [smul_eq_mul]
  calc
    _ = v.1 • L (1,0)+v.2 • L (0,1) := by
      ext <;> simp [act,matrixOf,smul_eq_mul] <;> ring
    _ = _ := by rw [← map_smul,← map_smul,← map_add,he]
theorem act_mul (A B:M2) (v:V2) :
    act (mul A B) v=act A (act B v) := by
  ext <;> simp [act,mul] <;> ring
theorem matrix_eq_of_act {A B:M2} (h:∀ v,act A v=act B v) : A=B := by
  cases A
  cases B
  have h1 := h (1,0)
  have h2 := h (0,1)
  simp [act] at h1 h2
  simp [M2.mk.injEq,h1.1,h1.2,h2.1,h2.2]
theorem act_id (v:V2) : act GL3.id v=v := by ext <;> simp [act,GL3.id]
theorem act_negId (v:V2) : act negId v= -v := by
  have h : (2:F) = -1 := by decide
  ext <;> simp [act,negId,h]

section Generic
variable {G₁ V:Type*} [Group G₁] [AddCommGroup V] [Module F V]
  [DistribMulAction G₁ V] [SMulCommClass G₁ F V]
def coordAction (e:V ≃ₗ[F] V2) (g:G₁) : V2 →ₗ[F] V2 where
  toFun v := e (g • e.symm v)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by simp [smul_comm]
def rho (e:V ≃ₗ[F] V2) (g:G₁) : M2 := matrixOf (coordAction e g)
theorem rho_act (e:V ≃ₗ[F] V2) (g:G₁) (v:V2) :
    act (rho e g) v=e (g • e.symm v) := matrixOf_act _ _
theorem rho_one (e:V ≃ₗ[F] V2) : rho e (1:G₁)=GL3.id := by
  apply matrix_eq_of_act
  intro v
  rw [rho_act,act_id,one_smul,e.apply_symm_apply]
theorem rho_mul (e:V ≃ₗ[F] V2) (g h:G₁) :
    rho e (g*h)=mul (rho e g) (rho e h) := by
  apply matrix_eq_of_act
  intro v
  rw [rho_act,act_mul,rho_act,rho_act,e.symm_apply_apply,mul_smul]
theorem scalar_from_orbits (e:V ≃ₗ[F] V2)
    (horb:∀ P:V,P≠0 → ∃ g:G₁,g • P ∉ Submodule.span F ({P}:Set V)) :
    ∃ g:G₁,∀ P:V,g • P= -P := by
  have hmoves (i:Fin 4) : ∃ g:G₁,¬fixes (rho e g) i := by
    let P := e.symm (line i)
    have hP : P≠0 := by
      intro h
      have hh := congrArg e h
      change e (e.symm (line i))=e 0 at hh
      rw [e.apply_symm_apply,map_zero] at hh
      exact line_ne_zero i hh
    obtain ⟨g,hg⟩ := horb P hP
    refine ⟨g,?_⟩
    intro h
    obtain ⟨r,hr⟩ := (fixes_iff _ _).mp h
    rw [rho_act,← e.apply_symm_apply (line i),← e.map_smul] at hr
    apply hg
    apply Submodule.mem_span_singleton.mpr
    exact ⟨r,by simpa [P] using (e.injective hr).symm⟩
  obtain ⟨g,hg⟩ := scalar_exists (rho e) (rho_one e) (rho_mul e) hmoves
  refine ⟨g,fun P => e.injective ?_⟩
  have h := rho_act e g (e P)
  rw [hg,act_negId,e.symm_apply_apply] at h
  rw [map_neg]
  exact h.symm
end Generic

noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_scalar_minus_one : ∃ g:G,∀ P:torsion Geo 3,g • P= -P := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI := actual_torsion_finite 3 (by decide)
  letI := Fintype.ofFinite (torsion Geo 3)
  let b := Module.finBasisOfFinrankEq F (torsion Geo 3) actual_three_torsion_finrank
  let e : torsion Geo 3 ≃ₗ[F] V2 := b.equivFun.trans (LinearEquiv.finTwoArrow F F)
  exact scalar_from_orbits e actual_three_orbit_escapes_span
end
#print axioms matrixOf_act
#print axioms rho_mul
#print axioms scalar_from_orbits
#print axioms actual_scalar_minus_one
end GPT62Null
