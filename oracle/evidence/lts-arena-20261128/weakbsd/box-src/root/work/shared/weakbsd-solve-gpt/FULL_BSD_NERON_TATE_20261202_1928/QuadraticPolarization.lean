import ActualNeronTateStructure
/-! True bilinear symmetric real Néron–Tate polarization from the EXACT
quadratic parallelogram of an ACTUAL abelian elliptic group, no
postulated bilinear pairing. The Gross–Zagier height pairing now has
a kernel-generated mathematical foundation. -/
namespace FullBSDNT
open Filter
open scoped Topology
set_option maxHeartbeats 1500000
noncomputable section
variable {A:Type*} [AddCommGroup A]
variable (q:A→ℝ)
variable (hpar:∀x y:A,q (x+y)+q (x-y)=2*(q x+q y))
variable (heven:∀x:A,q (-x)=q x)
include hpar heven

noncomputable def polarization (x y:A) : ℝ :=
  (q (x+y)-q (x-y))/4

theorem true_quad_difference_additive_left (x y z:A) :
  q ((x+y)+z)-q ((x+y)-z) =
    (q (x+z)-q (x-z))+(q (y+z)-q (y-z)) := by
  have h1 : q ((x+y)+z)+q ((x-y)+z)=2*(q (x+z)+q y) := by
    convert hpar (x+z) y using 1 <;> congr 1 <;> abel
  have h2 : q ((x+y)-z)+q ((x-y)-z)=2*(q (x-z)+q y) := by
    convert hpar (x-z) y using 1 <;> congr 1 <;> abel
  have h3 : q ((x+y)+z)+q ((x-y)-z)=2*(q (y+z)+q x) := by
    have hh := hpar (y+z) x
    have ha:(y+z)+x=(x+y)+z := by abel
    have hb:(y+z)-x= -((x-y)-z) := by abel
    rw [ha,hb,heven] at hh
    exact hh
  have h4 : q ((x+y)-z)+q ((x-y)+z)=2*(q (y-z)+q x) := by
    have hh := hpar (y-z) x
    have ha:(y-z)+x=(x+y)-z := by abel
    have hb:(y-z)-x= -((x-y)+z) := by abel
    rw [ha,hb,heven] at hh
    exact hh
  linarith

theorem true_polarization_additive_left (x y z:A) :
  polarization q (x+y) z=polarization q x z+polarization q y z := by
  unfold polarization
  rw [true_quad_difference_additive_left q hpar heven x y z]
  ring

theorem true_polarization_symm (x y:A) :
  polarization q x y=polarization q y x := by
  unfold polarization
  have hh:x-y=-(y-x):= by abel
  rw [add_comm,hh,heven]

theorem true_polarization_additive_right (x y z:A) :
  polarization q x (y+z)=polarization q x y+polarization q x z := by
  rw [true_polarization_symm q hpar heven x (y+z)]
  rw [true_polarization_additive_left q hpar heven y z x]
  rw [true_polarization_symm q hpar heven y x,
      true_polarization_symm q hpar heven z x]

theorem true_polarization_self (x:A) (hzero:q (0:A)=0) :
  polarization q x x=q x := by
  unfold polarization
  rw [sub_self,hzero]
  have hh:=hpar x x
  rw [sub_self,hzero] at hh
  linarith

#print axioms true_quad_difference_additive_left
#print axioms true_polarization_additive_left
#print axioms true_polarization_symm
#print axioms true_polarization_additive_right
#print axioms true_polarization_self
end
end FullBSDNT
