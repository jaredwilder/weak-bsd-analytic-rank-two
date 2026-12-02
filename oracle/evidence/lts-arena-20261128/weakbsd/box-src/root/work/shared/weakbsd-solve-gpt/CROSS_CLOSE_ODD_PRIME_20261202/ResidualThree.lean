import TriplingGroup
import KrullKummer
/-! Genuine residual 3-torsion geometry: the x-coordinate of a
nonzero 3-torsion point satisfies psi_3=0, and a Galois-stable
cyclic line forces sqrt(3) into the base field. -/
namespace CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem three_torsion_psi (b u v : K) (h : (curve b).toAffine.Nonsingular u v)
    (ht : 3 • (Point.some u v h) = 0) : psi b u=0 := by
  by_contra hp
  have hv : v≠0 := by
    intro hz
    have hy : v=(curve b).toAffine.negY u v := by simp [curve,Affine.negY,hz]
    rw [three_nsmul,Point.add_self_of_Y_eq hy,add_zero] at ht
    exact Point.some_ne_zero h ht
  obtain ⟨w,hw,he⟩ := triple_some_x b u v h hv hp
  rw [ht] at he
  exact Point.some_ne_zero hw he.symm

theorem three_torsion_converse (b u v : K) (h : (curve b).toAffine.Nonsingular u v)
    (hb : b≠0) (hp : psi b u=0) :
    3 • (Point.some u v h)=0 := by
  let E := (curve b).toAffine
  have he := (equation_f b u v).mp h.1
  have hv : v≠0 := by
    intro hz
    have hf : f b u=0 := by rw [←he,hz]; simp
    have hh := psi_f_bezout b u
    rw [hp,hf,mul_zero,mul_zero,zero_add] at hh
    exact (mul_ne_zero (by norm_num : (4:K)≠0) (pow_ne_zero _ hb)) hh.symm
  have hneg : v≠E.negY u v := by
    intro hh
    apply hv
    change v=(curve b).toAffine.negY u v at hh
    simp [curve,Affine.negY] at hh
    linear_combination hh/2
  have hsl : E.slope u u v v=(3*u^2-b)/(2*v) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    simp [E,curve,Affine.negY]
    ring_nf
  have hx : E.addX u u (E.slope u u v v)=u := by
    rw [hsl]
    simp [E,curve]
    field_simp [hv]
    unfold psi at hp
    unfold f at he
    linear_combination -hp-12*u*he
  have hy : E.addY u u v (E.slope u u v v)=E.negY u v := by
    unfold Affine.addY Affine.negAddY
    rw [hx,sub_self,mul_zero,zero_add]
  have hdouble : Point.some u v h+Point.some u v h = -Point.some u v h := by
    rw [Point.add_self_of_Y_ne hneg,Point.neg_some,Point.some.injEq]
    exact ⟨hx,hy⟩
  rw [three_nsmul,hdouble,add_neg_cancel]

theorem psi_root_square_three (b u : K) (hb : b≠0) (hp : psi b u=0) :
    IsSquare (3:K) := by
  refine ⟨3*(u^2-b)/(2*b),?_⟩
  field_simp [hb]
  unfold psi at hp
  linear_combination -hp

section Galois
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [DecidableEq k] [DecidableEq L]
variable (b : k)

theorem base_curve_eq :
    (curve b).toAffine.baseChange L=(curve (algebraMap k L b)).toAffine := by
  ext <;> simp [curve,WeierstrassCurve.baseChange]

/-- A nonzero rationally stable cyclic 3-subgroup is impossible over
a field not containing sqrt(3). No Galois irreducibility theorem
or division polynomial correctness is assumed. -/
theorem no_stable_three_line (hb : b≠0) (h3 : ¬IsSquare (3:k))
    (P : ((curve b).toAffine.baseChange L).Point) (hp : 3 • P=0) (hn : P≠0)
    (hstable : ∀ g : L ≃ₐ[k] L, g • P=P ∨ g • P= -P) : False := by
  cases P with
  | zero => exact hn rfl
  | some x y h =>
    have hfixed (g : L ≃ₐ[k] L) : g x=x := by
      rcases hstable g with hg|hg
      · rw [galois_smul_eq,Point.map_some] at hg
        exact (Point.some.inj hg).1
      · rw [galois_smul_eq,Point.map_some,Point.neg_some] at hg
        exact (Point.some.inj hg).1
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr hfixed
    have hp' : psi (algebraMap k L b) x=0 := by
      have haux : ∀ h' : ((curve b).toAffine.baseChange L).Nonsingular x y,
          3 • (Point.some x y h')=0 → psi (algebraMap k L b) x=0 := by
        rw [base_curve_eq (L:=L) b]
        intro h' hp'
        exact three_torsion_psi _ _ _ h' hp'
      exact haux h hp
    have hz : algebraMap k L (psi b u)=0 := by
      unfold psi at hp' ⊢
      simpa only [map_sub,map_mul,map_pow,map_ofNat,hu] using hp'
    have hzero : psi b u=0 := (algebraMap k L).injective (by simpa using hz)
    exact h3 (psi_root_square_three b u hb hzero)
end Galois

#print axioms three_torsion_psi
#print axioms three_torsion_converse
#print axioms psi_root_square_three
#print axioms no_stable_three_line
end CrossCloseOdd
