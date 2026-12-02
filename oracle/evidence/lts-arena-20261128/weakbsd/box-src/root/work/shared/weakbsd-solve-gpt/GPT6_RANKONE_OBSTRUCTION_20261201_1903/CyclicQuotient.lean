import K5000FirstMomentOnly
import Mathlib
/-!
A rigorous algebraic alternative to treating Gross--Zagier--Kolyvagin
as a black box. The Mordell--Weil group of the true rank-THREE E2605
cannot have a cyclic subgroup with torsion quotient. This reduces the
analytic-rank-one exclusion to an Euler-system finite-index-generator
statement for ONE actual curve, which is exactly the missing arithmetic
core. The quotient-torsion hypothesis is *not* asserted as proved.
-/
namespace GPT6RankOneObstruction
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

abbrev MW := (W 2605).toAffine.Point

def cyclicSubgroup (P : MW) : Submodule ℤ MW :=
  Submodule.span ℤ ({P} : Set MW)

/-- For ANY P in E2605(Q), E2605(Q)/Z*P has positive rank,
so it CANNOT be a torsion abelian group. This is unconditional arithmetic,
using the already kernel-checked exact rank 3. -/
theorem no_cyclic_torsion_quotient (P : MW) :
    ¬ Module.IsTorsion ℤ (MW ⧸ cyclicSubgroup P) := by
  intro htor
  have hzero : Module.rank ℤ (MW ⧸ cyclicSubgroup P) = 0 :=
    htor.rank_eq_zero
  have hcyc : Module.rank ℤ (cyclicSubgroup P) ≤ 1 := by
    change Module.rank ℤ (Submodule.span ℤ ({P} : Set MW)) ≤ 1
    have hh := rank_span_le (R:=ℤ) ({P} : Set MW)
    simpa using hh
  have hrank : Module.rank ℤ MW = 3 :=
    (Module.rank_eq_ofNat_iff_finrank_eq_ofNat (R:=ℤ) (M:=MW) 3).mpr
      FearlessClose2605Final.rank_exact
  have hr := (cyclicSubgroup P).rank_quotient_add_rank
  rw [hzero,zero_add,hrank] at hr
  have hbad : (3:Cardinal) ≤ 1 := hr ▸ hcyc
  norm_num at hbad

/-- A rank-one Euler system capable of forcing a cyclic finite-index
subgroup would exclude analytic order=1 at E2605. The precise one-way
arithmetic theorem remains to be formalized; no GZK axiom is inserted. -/
theorem first_moment_zero_of_rankone_cyclic_euler_system
    (hEuler : FearlessExplicitClose.H 1 ≠ 0 →
       ∃ P : MW, Module.IsTorsion ℤ (MW ⧸ cyclicSubgroup P)) :
    FearlessExplicitClose.H 1 = 0 := by
  by_contra hn
  obtain ⟨P,hP⟩ := hEuler hn
  exact no_cyclic_torsion_quotient P hP

/-- The entire E2605 BSD equality can be derived from ONE very concrete
rank-one Heegner/Euler-system finite-index statement; the true third
central Mellin moment is already unconditionally nonzero. -/
theorem E2605_weakBSD_of_rankone_cyclic_euler_system
    (hEuler : FearlessExplicitClose.H 1 ≠ 0 →
       ∃ P : MW, Module.IsTorsion ℤ (MW ⧸ cyclicSubgroup P)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact (GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero).mpr
    (first_moment_zero_of_rankone_cyclic_euler_system hEuler)

#print axioms no_cyclic_torsion_quotient
#print axioms first_moment_zero_of_rankone_cyclic_euler_system
#print axioms E2605_weakBSD_of_rankone_cyclic_euler_system
end GPT6RankOneObstruction
