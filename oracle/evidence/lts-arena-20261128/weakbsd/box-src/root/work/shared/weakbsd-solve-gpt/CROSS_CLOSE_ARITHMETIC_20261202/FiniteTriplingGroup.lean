import FiniteTriplingPoly
/-! Genuine tripling law on the actual Mathlib group, and surjectivity
of multiplication by three on short j=1728 curves over algebraically
closed characteristic-zero fields. -/
namespace CrossCloseFiniteTripling
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NeZero (2:K)] [DecidableEq K]
open CrossCloseOdd
theorem curve_elliptic (b : K) (hb : b≠0) : (curve b).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have h2: (2:K)≠0:=NeZero.ne _
  have h64: (64:K)≠0 := by simpa only [show (2:K)^6=64 by ring] using pow_ne_zero 6 h2
  simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,hb,h2,eight_ne (K:=K)]
theorem equation_f (b u v : K) : (curve b).toAffine.Equation u v ↔ v^2=CrossCloseOdd.f b u := by
  rw [Affine.equation_iff]
  simp [curve,CrossCloseOdd.f,sub_eq_add_neg]

theorem tripling_coordinate (b u v : K) (hv : v≠0) (he : v^2=CrossCloseOdd.f b u)
    (hp : psi b u≠0) :
    let m := (3*u^2-b)/(2*v)
    let U := m^2-2*u
    let V := m*(u-U)-v
    u-U≠0 ∧ ((v-V)/(u-U))^2-u-U=phi b u/(psi b u)^2 := by
  dsimp only
  let m := (3*u^2-b)/(2*v)
  let U := m^2-2*u
  let V := m*(u-U)-v
  change u-U≠0 ∧ ((v-V)/(u-U))^2-u-U=phi b u/(psi b u)^2
  have hh : u-U=psi b u/(4*v^2) := by
    unfold U m psi
    field_simp [hv,NeZero.ne (2:K),four_ne (K:=K)]
    unfold CrossCloseOdd.f at he
    linear_combination 48*u*he
  have hU : u-U≠0 := by rw [hh]; exact div_ne_zero hp (mul_ne_zero (four_ne (K:=K)) (pow_ne_zero _ hv))
  refine ⟨hU,?_⟩
  have hsl : (v-V)/(u-U) = 8*v^3/psi b u - m := by
    unfold V
    calc
      _ = 2*v/(u-U)-m := by field_simp [hU]; ring
      _ = _ := by rw [hh]; field_simp [hp,hv,NeZero.ne (2:K)]; ring
  rw [hsl]
  unfold U
  rw [phi_identity]
  have hg : (3*u^2-b)*psi b u-8*(CrossCloseOdd.f b u)^2=g b u := by
    unfold psi CrossCloseOdd.f g
    ring
  have hcalc :
      (8*v^3/psi b u-m)^2-u-(m^2-2*u) =
        u+64*v^6/(psi b u)^2-8*v^2*(3*u^2-b)/psi b u := by
    unfold m
    field_simp [hp,hv,NeZero.ne (2:K)]
    ring
  rw [hcalc,show v^6=(v^2)^3 by ring,he,←hg]
  field_simp [hp]
  ring

theorem triple_some_x (b u v : K) (h : (curve b).toAffine.Nonsingular u v)
    (hv : v≠0) (hp : psi b u≠0) :
    ∃ w : K, ∃ hw : (curve b).toAffine.Nonsingular (phi b u/(psi b u)^2) w,
      3 • (Point.some u v h) = Point.some (phi b u/(psi b u)^2) w hw := by
  let E := (curve b).toAffine
  let Q : E.Point := Point.some u v h
  let m := (3*u^2-b)/(2*v)
  let U := m^2-2*u
  let V := m*(u-U)-v
  have hy : v ≠ E.negY u v := by
    intro he
    apply hv
    change v = (curve b).toAffine.negY u v at he
    simp [curve,Affine.negY] at he
    have hh : (2:K)*v=0 := by linear_combination he
    exact (mul_eq_zero.mp hh).resolve_left (NeZero.ne _)
  have hsl : E.slope u u v v=m := by
    rw [Affine.slope_of_Y_ne rfl hy]
    change (3*u^2+2*(curve b).a₂*u+(curve b).a₄-(curve b).a₁*v)/
      (v-E.negY u v)=m
    simp [E,curve,Affine.negY,m]
    ring_nf
  have hX : E.addX u u (E.slope u u v v)=U := by
    rw [hsl]
    simp [E,curve,U]
    ring
  have hY : E.addY u u v (E.slope u u v v)=V := by
    unfold Affine.addY Affine.negAddY Affine.negY
    rw [hX,hsl]
    simp [E,curve,V]
    ring
  have h2 := Affine.nonsingular_add h h (fun hh => hy hh.2)
  change E.Nonsingular (E.addX u u (E.slope u u v v))
    (E.addY u u v (E.slope u u v v)) at h2
  rw [hX,hY] at h2
  have hdouble : Q+Q=Point.some U V h2 := by
    change Point.some u v h+Point.some u v h=_
    rw [Point.add_self_of_Y_ne hy,Point.some.injEq]
    exact ⟨hX,hY⟩
  have he := (equation_f b u v).mp h.1
  obtain ⟨hUne,htr⟩ := tripling_coordinate b u v hv he hp
  have hxne : u≠U := sub_ne_zero.mp hUne
  let l := E.slope u U v V
  have hl : l=(v-V)/(u-U) := Affine.slope_of_X_ne hxne
  have hx : E.addX u U l=phi b u/(psi b u)^2 := by
    rw [hl]
    simpa [E,curve,Affine.addX] using htr
  have hsum : E.Nonsingular (E.addX u U l) (E.addY u U v l) :=
    Affine.nonsingular_add h h2 (fun hh => hxne hh.1)
  rw [hx] at hsum
  refine ⟨E.addY u U v l,hsum,?_⟩
  change 3 • Q=_
  rw [three_nsmul,hdouble]
  change Point.some u v h+Point.some U V h2=_
  rw [Point.add_of_X_ne hxne,Point.some.injEq]
  exact ⟨hx,rfl⟩

theorem congruent_triple_surjective [IsAlgClosed K] (b : K) (hb : b≠0)
    (P : (curve b).toAffine.Point) : ∃ Q : (curve b).toAffine.Point, 3 • Q=P := by
  let E := (curve b).toAffine
  haveI : (curve b).IsElliptic := curve_elliptic b hb
  cases P with
  | zero => exact ⟨0,by change 3 • (0:E.Point)=0; simp⟩
  | some x y h =>
    by_cases hy : y=0
    · have hneg : y=E.negY x y := by simp [E,curve,Affine.negY,hy]
      refine ⟨Point.some x y h,?_⟩
      rw [three_nsmul,Point.add_self_of_Y_eq hneg,add_zero]
    · have he := (equation_f b x y).mp h.1
      have hf : CrossCloseOdd.f b x≠0 := he ▸ pow_ne_zero 2 hy
      obtain ⟨u,hp,hu,hphi⟩ := root_exists b x hb hf
      obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (CrossCloseOdd.f b u) (n:=2) (by decide)
      have hv0 : v≠0 := by intro h0; simp [h0] at hv; exact hu hv.symm
      have hQ : E.Nonsingular u v := equation_iff_nonsingular.mp ((equation_f b u v).mpr hv)
      obtain ⟨w,hw,hthree⟩ := triple_some_x b u v hQ hv0 hp
      have hx : phi b u/(psi b u)^2=x := (div_eq_iff (pow_ne_zero _ hp)).mpr hphi
      have hw' : E.Nonsingular x w := hx ▸ hw
      have hthree' : 3 • (Point.some u v hQ) = Point.some x w hw' := by
        rw [hthree,Point.some.injEq]
        exact ⟨hx,rfl⟩
      have hwy : w^2=y^2 := ((equation_f b x w).mp hw'.1).trans he.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwy with heq|heq
      · subst w
        exact ⟨Point.some u v hQ,hthree'⟩
      · refine ⟨-Point.some u v hQ,?_⟩
        rw [smul_neg,hthree',Point.neg_some,Point.some.injEq]
        exact ⟨rfl,by simp [E,curve,Affine.negY,heq]⟩
#print axioms tripling_coordinate
#print axioms triple_some_x
#print axioms congruent_triple_surjective
end CrossCloseFiniteTripling
