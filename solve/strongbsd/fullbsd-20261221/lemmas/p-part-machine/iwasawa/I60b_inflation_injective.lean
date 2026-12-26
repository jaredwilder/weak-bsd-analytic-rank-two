-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

/-! The algebraic core of inflation-restriction at H^1, the exactness the control theorem runs on:
a crossed homomorphism whose restriction to a normal subgroup H is a coboundary is cohomologous to one
that vanishes on H, and such a crossed homomorphism is constant on H-cosets with values in A^H, so it is
inflated from G/H. -/

section InfRes
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- subtracting the coboundary of a keeps a crossed homomorphism crossed. -/
theorem crossed_sub_coboundary (f : G → A) (hf : ∀ g h, f (g * h) = f g + g • f h) (a : A) :
    ∀ g h, (fun x => f x - (x • a - a)) (g * h) =
      (fun x => f x - (x • a - a)) g + g • (fun x => f x - (x • a - a)) h := by
  intro g h
  simp only [hf, mul_smul, smul_sub]
  abel

/-- if the restriction to H is the coboundary of a, then f - d a vanishes on H. -/
theorem crossed_sub_vanishes (H : Subgroup G) (f : G → A) (a : A)
    (hres : ∀ h ∈ H, f h = h • a - a) : ∀ h ∈ H, (fun x => f x - (x • a - a)) h = 0 := by
  intro h hh
  simp [hres h hh]

/-- a crossed homomorphism vanishing on a normal subgroup H is constant on H-cosets ... -/
theorem crossed_vanish_coset (H : Subgroup G) (f : G → A) (hf : ∀ g h, f (g * h) = f g + g • f h)
    (h0 : ∀ h ∈ H, f h = 0) (g h : G) (hh : h ∈ H) : f (g * h) = f g := by
  rw [hf, h0 h hh, smul_zero, add_zero]

/-- ... and takes values in A^H. -/
theorem crossed_vanish_invariant (H : Subgroup G) [hN : H.Normal] (f : G → A)
    (hf : ∀ g h, f (g * h) = f g + g • f h) (h0 : ∀ h ∈ H, f h = 0) (g h : G) (hh : h ∈ H) :
    h • f g = f g := by
  have hc : g⁻¹ * h * g ∈ H := by
    have := hN.conj_mem h hh g⁻¹
    simpa using this
  have e : h * g = g * (g⁻¹ * h * g) := by group
  have h2 : f (h * g) = h • f g := by rw [hf, h0 h hh, zero_add]
  have h3 : f (h * g) = f g := by rw [e, hf, h0 _ hc, smul_zero, add_zero]
  exact h2.symm.trans h3

/-- **Inflation-restriction at H^1 (cocycle form)**: a crossed homomorphism whose restriction to a
normal subgroup H is a coboundary is, after subtracting a coboundary, constant on H-cosets with values
fixed by H. -/
theorem inflation_restriction_core (H : Subgroup G) [H.Normal] (f : G → A)
    (hf : ∀ g h, f (g * h) = f g + g • f h) (a : A) (hres : ∀ h ∈ H, f h = h • a - a) :
    ∃ f' : G → A, (∀ x, f x = f' x + (x • a - a)) ∧ (∀ g h, f' (g * h) = f' g + g • f' h) ∧
      (∀ g, ∀ h ∈ H, f' (g * h) = f' g) ∧ (∀ g, ∀ h ∈ H, h • f' g = f' g) := by
  refine ⟨fun x => f x - (x • a - a), fun x => (sub_add_cancel _ _).symm, crossed_sub_coboundary f hf a,
    fun g h hh => crossed_vanish_coset H _ (crossed_sub_coboundary f hf a)
      (crossed_sub_vanishes H f a hres) g h hh,
    fun g h hh => crossed_vanish_invariant H _ (crossed_sub_coboundary f hf a)
      (crossed_sub_vanishes H f a hres) g h hh⟩


/-- **inflation is injective (cocycle form)**: if a crossed homomorphism vanishing on H is the
coboundary of b on G, then b is H-fixed, so the class is already trivial on G/H with values in A^H. -/
theorem inflation_injective_core (H : Subgroup G) (f' : G → A) (h0 : ∀ h ∈ H, f' h = 0) (b : A)
    (hb : ∀ x, f' x = x • b - b) : ∀ h ∈ H, h • b = b := by
  intro h hh
  have e := hb h
  rw [h0 h hh] at e
  exact sub_eq_zero.mp e.symm

/-- a crossed homomorphism constant on H-cosets descends to G/H. -/
def descend (H : Subgroup G) (f' : G → A) (hc : ∀ g, ∀ h ∈ H, f' (g * h) = f' g) : G ⧸ H → A :=
  Quotient.lift (s := QuotientGroup.leftRel H) f' (fun a b hab => by
    have hm : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    calc f' a = f' (a * (a⁻¹ * b)) := (hc a _ hm).symm
      _ = f' b := by rw [mul_inv_cancel_left])

theorem descend_mk (H : Subgroup G) (f' : G → A) (hc : ∀ g, ∀ h ∈ H, f' (g * h) = f' g) (g : G) :
    descend H f' hc (QuotientGroup.mk g) = f' g := rfl

/-- the descended map satisfies the crossed identity on G/H (with the G-action, which on its values
in A^H factors through G/H). -/
theorem descend_crossed (H : Subgroup G) [H.Normal] (f' : G → A)
    (hf : ∀ g h, f' (g * h) = f' g + g • f' h) (hc : ∀ g, ∀ h ∈ H, f' (g * h) = f' g) (g k : G) :
    descend H f' hc (QuotientGroup.mk g * QuotientGroup.mk k) =
      descend H f' hc (QuotientGroup.mk g) + g • descend H f' hc (QuotientGroup.mk k) := by
  rw [← QuotientGroup.mk_mul, descend_mk, descend_mk, descend_mk, hf]

end InfRes

#print axioms inflation_injective_core
#print axioms descend_crossed
