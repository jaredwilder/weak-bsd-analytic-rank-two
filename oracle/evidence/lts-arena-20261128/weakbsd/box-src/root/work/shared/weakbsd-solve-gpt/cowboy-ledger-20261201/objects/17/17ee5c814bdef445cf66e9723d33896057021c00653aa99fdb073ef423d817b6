import FormalConjectures.Millennium.BSD
import Mathlib
/-! An obstruction to lowering rank via isogeny-like arithmetic maps. -/
namespace FearlessTransfer
theorem rank_le_of_torsion_kernel (A B : Type)
    [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ B]
    (f : A →ₗ[ℤ] B) (hf : f.ker ≤ Submodule.torsion ℤ A) :
    Module.finrank ℤ A ≤ Module.finrank ℤ B := by
  rw [← finrank_quotient_eq_of_le_torsion hf, f.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le f.range

theorem rank_invariant_of_dual_maps (A B : Type)
    [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Module.Finite ℤ B]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A) (d : ℤ) (hd : d ≠ 0)
    (h1 : ∀ a, g (f a) = d • a)
    (h2 : ∀ b, f (g b) = d • b) :
    Module.finrank ℤ A = Module.finrank ℤ B := by
  have hf : f.ker ≤ Submodule.torsion ℤ A := by
    intro a ha
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨d,mem_nonZeroDivisors_of_ne_zero hd⟩,?_⟩
    change d • a = 0
    rw [← h1 a, LinearMap.mem_ker.mp ha, map_zero]
  have hg : g.ker ≤ Submodule.torsion ℤ B := by
    intro b hb
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨d,mem_nonZeroDivisors_of_ne_zero hd⟩,?_⟩
    change d • b = 0
    rw [← h2 b, LinearMap.mem_ker.mp hb, map_zero]
  exact le_antisymm (rank_le_of_torsion_kernel A B f hf)
    (rank_le_of_torsion_kernel B A g hg)

theorem product_order_transfer (F G H : ℂ → ℂ) (a b : ℕ)
    (hf : AnalyticAt ℂ F 1) (hg : AnalyticAt ℂ G 1)
    (hprod : H = F * G) (ha : analyticOrderAt F 1 = a)
    (hab : analyticOrderAt H 1 = (a+b:ℕ)) :
    analyticOrderAt G 1 = b := by
  rw [hprod, analyticOrderAt_mul hf hg, ha, Nat.cast_add] at hab
  cases h : analyticOrderAt G 1 with
  | top => rw [h, add_top, ← Nat.cast_add] at hab; exact False.elim (ENat.top_ne_natCast _ hab)
  | coe n =>
    rw [h, ← Nat.cast_add, ← Nat.cast_add] at hab
    have he : a+n = a+b := by exact_mod_cast hab
    simp [show n=b by omega]

#print axioms rank_le_of_torsion_kernel
#print axioms rank_invariant_of_dual_maps
#print axioms product_order_transfer
end FearlessTransfer
