import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
/-! Polynomial graph of the genuine affine group law, including infinity,
opposite points, tangent and secant. Inverse witnesses encode nonzero
denominators; no inequalities are erased by specialization. -/
namespace GPT62Null
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
def short {R : Type*} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨0,0,0,-a^2,0⟩
def eqn {R : Type*} [CommRing R] (a : R) (p : R×R) : R :=
  p.2^2-p.1^3+a^2*p.1
def equations {R : Type*} [CommRing R] (a : R) (b c d tangent : Bool)
    (p q r : R×R) (m inv : R) : List R :=
  if b then
    if c=d then [r.1-q.1,r.2-q.2] else [1]
  else if c then
    if b=d then [r.1-p.1,r.2-p.2] else [1]
  else if d then [p.1-q.1,p.2+q.2]
  else
    (if tangent then
      [p.1-q.1,p.2-q.2,2*p.2*inv-1,2*p.2*m-(3*p.1^2-a^2)]
     else [(p.1-q.1)*inv-1,(p.1-q.1)*m-(p.2-q.2)]) ++
    [r.1-(m^2-p.1-q.1),r.2-(m*(p.1-r.1)-p.2)]

def valid {R : Type*} [Zero R] (l : List R) : Prop := ∀ x ∈ l, x=0
@[simp] theorem valid_nil {R : Type*} [Zero R] : valid ([] : List R) := by simp [valid]
@[simp] theorem valid_cons {R : Type*} [Zero R] (x : R) (xs : List R) :
    valid (x::xs) ↔ x=0 ∧ valid xs := by simp [valid,or_imp,forall_and]
@[simp] theorem valid_append {R : Type*} [Zero R] (xs ys : List R) :
    valid (xs++ys) ↔ valid xs ∧ valid ys := by simp [valid,or_imp,forall_and]
theorem equations_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T)
    (a : R) (b c d t : Bool) (p q r : R×R) (m i : R) :
    (equations a b c d t p q r m i).map f =
      equations (f a) b c d t (f p.1,f p.2) (f q.1,f q.2) (f r.1,f r.2) (f m) (f i) := by
  cases b <;> cases c <;> cases d <;> cases t <;> simp [equations,map_ofNat]

section Field
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
theorem elliptic (a : K) (ha : a≠0) : (short a).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  simp [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,ha]

theorem nonsing (a : K) (ha : a≠0) (p : K×K) (h : eqn a p=0) :
    (short a).toAffine.Nonsingular p.1 p.2 := by
  letI := elliptic a ha
  apply equation_iff_nonsingular.mp
  apply ((short a).toAffine.equation_iff _ _).mpr
  simp [short]
  unfold eqn at h
  linear_combination h

def pack (a : K) (ha : a≠0) (b : Bool) (p : K×K) (h : eqn a p=0) :
    (short a).toAffine.Point :=
  if b then 0 else .some _ _ (nonsing a ha p h)

def flag (a : K) : (short a).toAffine.Point → Bool
  | .zero => true
  | .some .. => false
def coords (a : K) : (short a).toAffine.Point → K×K
  | .zero => (0,0)
  | .some x y _ => (x,y)

theorem coords_eqn (a : K) (P : (short a).toAffine.Point) : eqn a (coords a P)=0 := by
  cases P with
  | zero => simp [coords,eqn]
  | some x y h =>
    have hh := ((short a).toAffine.equation_iff x y).mp h.1
    simp [short] at hh
    simp only [coords,eqn]
    linear_combination hh

theorem pack_coords (a : K) (ha : a≠0) (P : (short a).toAffine.Point) :
    pack a ha (flag a P) (coords a P) (coords_eqn a P)=P := by
  cases P <;> rfl

theorem flag_pack (a : K) (ha : a≠0) (b : Bool) (p : K×K) (h : eqn a p=0) :
    flag a (pack a ha b p h)=b := by cases b <;> rfl

theorem coords_pack_false (a : K) (ha : a≠0) (p : K×K) (h : eqn a p=0) :
    coords a (pack a ha false p h)=p := by cases p; rfl

theorem eqn_map {F : Type*} [CommRing F] (f : K→+*F) (a : K) (p : K×K) :
    f (eqn a p)=eqn (f a) (f p.1,f p.2) := by simp [eqn]

theorem pack_add_sound (a : K) (ha : a≠0) (b c d t : Bool)
    (p q r : K×K) (m i : K)
    (hp : eqn a p=0) (hq : eqn a q=0) (hr : eqn a r=0)
    (h : valid (equations a b c d t p q r m i)) :
    pack a ha b p hp + pack a ha c q hq = pack a ha d r hr := by
  cases b <;> cases c <;> cases d
  all_goals simp [equations] at h
  all_goals try contradiction
  all_goals simp only [pack,Bool.false_eq_true,Bool.true_eq,if_false,if_true]
  · -- finite secant or tangent
    cases t
    · simp [equations] at h
      obtain ⟨⟨hi,hm⟩,hx,hy⟩ := h
      have hn : p.1≠q.1 := by intro he; simp [he] at hi
      have hs : (short a).toAffine.slope p.1 q.1 p.2 q.2=m := by
        rw [slope_of_X_ne hn]
        apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
        linear_combination -hm
      rw [Point.add_of_X_ne hn,Point.some.injEq,hs]
      constructor
      · simp [addX,short]
        linear_combination -hx
      · simp [addX,addY,negAddY,negY,short]
        linear_combination -hy + m*hx
    · simp [equations] at h
      obtain ⟨⟨hxx,hyy,hi,hm⟩,hx,hy⟩ := h
      have hxx' := sub_eq_zero.mp hxx
      have hyy' := sub_eq_zero.mp hyy
      have hn : p.2≠(short a).toAffine.negY q.1 q.2 := by
        simp [negY,short,← hyy']
        intro he
        have h0 : p.2=0 := by linear_combination he/2
        simp [h0] at hi
      have hs : (short a).toAffine.slope p.1 q.1 p.2 q.2=m := by
        rw [slope_of_Y_ne hxx' hn]
        simp [short,negY]
        have hd : p.2+p.2≠0 := by
          intro h0
          have he : p.2=0 := by linear_combination h0/2
          simp [he] at hi
        apply (div_eq_iff hd).mpr
        linear_combination -hm
      rw [Point.add_of_Y_ne hn,Point.some.injEq,hs]
      constructor
      · simp [addX,short]
        linear_combination -hx
      · simp [addX,addY,negAddY,negY,short]
        linear_combination -hy + m*hx
  · obtain ⟨hx,hy⟩ := h
    apply Point.add_of_Y_eq (sub_eq_zero.mp hx)
    simp [negY,short]
    linear_combination hy
  · obtain ⟨hx,hy⟩ := h
    rw [add_zero,Point.some.injEq]
    exact ⟨(sub_eq_zero.mp hx).symm,(sub_eq_zero.mp hy).symm⟩
  · obtain ⟨hx,hy⟩ := h
    rw [zero_add,Point.some.injEq]
    exact ⟨(sub_eq_zero.mp hx).symm,(sub_eq_zero.mp hy).symm⟩
  · exact zero_add _
end Field
#print axioms pack_add_sound
end GPT62Null
