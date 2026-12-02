import ActualTripleDescent
import Mathlib.FieldTheory.KrullTopology
/-! Genuine Krull-continuity of the algebraic Kummer cocycles. We
implement continuous H¹ as the quotient of locally constant cocycles
by coboundaries, represented by a submodule of Mathlib algebraic H¹.
For discrete coefficients locally constant is precisely continuous. -/
namespace CrossCloseKrull
open scoped Pointwise Topology
open Filter groupCohomology CrossCloseKummerFp CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]
  [DecidableEq k] [DecidableEq K]

theorem coordinate_locally_constant (x : K) (g : K ≃ₐ[k] K) :
    ∀ᶠ h in 𝓝 g, h x = g x := by
  let S := MulAction.stabilizer (K ≃ₐ[k] K) x
  have ho : IsOpen (g • (S : Set (K ≃ₐ[k] K))) :=
    (stabilizer_isOpen_of_isIntegral (K:=k) x).smul g
  have hg : g ∈ g • (S : Set (K ≃ₐ[k] K)) :=
    Set.mem_smul_set.mpr ⟨1,S.one_mem,by simp⟩
  filter_upwards [ho.mem_nhds hg] with h hh
  obtain ⟨s,hs,rfl⟩ := Set.mem_smul_set.mp hh
  have hs' : s x=x := MulAction.mem_stabilizer_iff.mp hs
  change g (s x)=g x
  rw [hs']

theorem point_locally_constant (E : Affine k) (Q : (E.baseChange K).Point)
    (g : K ≃ₐ[k] K) : ∀ᶠ h in 𝓝 g, h • Q=g • Q := by
  cases Q with
  | zero =>
    filter_upwards with h
    change h • (0:(E.baseChange K).Point)=g • (0:(E.baseChange K).Point)
    simp
  | some x y hQ =>
    filter_upwards [coordinate_locally_constant x g,coordinate_locally_constant y g]
      with h hx hy
    rw [galois_smul_eq,galois_smul_eq,Point.map_some,Point.map_some,Point.some.injEq]
    exact ⟨hx,hy⟩

theorem point_stabilizer_open (E : Affine k) (Q : (E.baseChange K).Point) :
    IsOpen (MulAction.stabilizer (K ≃ₐ[k] K) Q : Set (K ≃ₐ[k] K)) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hg' : g • Q=Q := MulAction.mem_stabilizer_iff.mp hg
  filter_upwards [point_locally_constant E Q g] with h hh
  exact MulAction.mem_stabilizer_iff.mpr (hh.trans hg')

section Generic
variable {G A : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [DistribMulAction G A]
variable (G A)
def LocallyConstantMap (f : G → A) : Prop :=
  ∀ g, ∀ᶠ h in 𝓝 g, f h=f g

theorem locallyConstant_continuous [TopologicalSpace A] [DiscreteTopology A] (f : G → A) :
    LocallyConstantMap G A f ↔ Continuous f := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro h g
    change Tendsto f (𝓝 g) (𝓝 (f g))
    rw [nhds_discrete A]
    exact Filter.tendsto_pure.mpr (h g)
  · intro h g
    have hh := h g
    change Tendsto f (𝓝 g) (𝓝 (f g)) at hh
    rw [nhds_discrete A] at hh
    exact Filter.tendsto_pure.mp hh

/-- Submodule of actual Mathlib algebraic 1-cocycles consisting of
continuous cocycles with the discrete coefficient topology. -/
def contCocycles (p : ℕ) :
    Submodule (ZMod p) (cocycles₁ (Rep.ofDistribMulAction (ZMod p) G (torsion A p))) where
  carrier := {c | LocallyConstantMap G (torsion A p) c}
  zero_mem' := by intro g; filter_upwards with h; rfl
  add_mem' := by
    intro a b ha hb g
    filter_upwards [ha g,hb g] with h h1 h2
    change a h+b h=a g+b g
    rw [h1,h2]
  smul_mem' := by
    intro r a ha g
    filter_upwards [ha g] with h hh
    change r • a h=r • a g
    rw [hh]

noncomputable def contClasses (p : ℕ) : Submodule (ZMod p) (H G A p) :=
  (contCocycles G A p).map (H1π (Rep.ofDistribMulAction (ZMod p) G (torsion A p))).hom

variable {G A}
theorem kummer_locallyConstant (p : ℕ) (Q : A) (hQ : p • Q ∈ fixed G A)
    (hact : ∀ g : G, ∀ᶠ h in 𝓝 g, h • Q=g • Q) :
    cocycle p Q hQ ∈ contCocycles G A p := by
  intro g
  filter_upwards [hact g] with h hh
  apply Subtype.ext
  change h • Q-Q=g • Q-Q
  rw [hh]

theorem kummer_class_continuous (p : ℕ) (Q : A) (hQ : p • Q ∈ fixed G A)
    (hact : ∀ g : G, ∀ᶠ h in 𝓝 g, h • Q=g • Q) :
    klass p Q hQ ∈ contClasses G A p :=
  ⟨cocycle p Q hQ,kummer_locallyConstant p Q hQ hact,rfl⟩
end Generic

theorem actual_elliptic_kummer_class_continuous (E : Affine k) (p : ℕ)
    (Q : (E.baseChange K).Point)
    (hQ : p • Q ∈ fixed (K ≃ₐ[k] K) (E.baseChange K).Point) :
    klass p Q hQ ∈ contClasses (K ≃ₐ[k] K) (E.baseChange K).Point p :=
  kummer_class_continuous p Q hQ (point_locally_constant E Q)

#print axioms coordinate_locally_constant
#print axioms point_stabilizer_open
#print axioms locallyConstant_continuous
#print axioms contCocycles
#print axioms actual_elliptic_kummer_class_continuous
end CrossCloseKrull
