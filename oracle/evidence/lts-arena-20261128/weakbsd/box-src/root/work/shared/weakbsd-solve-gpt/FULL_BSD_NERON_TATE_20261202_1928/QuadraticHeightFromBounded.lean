import ActualE2605NeronTateHeight
/-! KEY mathematical backbone of true Néron–Tate quadraticity:
Any function F on an ACTUAL abelian group with exact 4-scaling
F(2x)=4F(x), uniformly bounded difference from a quasi-parallelogram
function h, must satisfy the EXACT quadratic parallelogram law.
This replaces assuming the true quadratic law. -/
namespace FullBSDNT
open Filter
open scoped Topology
set_option maxHeartbeats 1500000
noncomputable section
variable {A:Type*} [AddCommGroup A]
variable (h F:A→ℝ) (C D:ℝ)
variable (herr:∀x:A,|F x-h x|≤C)
variable (happ:∀x y:A,|(h (x+y)+h (x-y))-2*(h x+h y)|≤D)
variable (hfour:∀x:A,F (x+x)=4*F x)
include herr happ hfour

private def qdefect (x y:A) : ℝ :=
  (F (x+y)+F (x-y))-2*(F x+F y)

private theorem qdefect_bound (x y:A) :
  |qdefect F x y| ≤ D+6*C := by
  have hxy:=happ x y
  have hp:=herr (x+y)
  have hm:=herr (x-y)
  have hx:=herr x
  have hy:=herr y
  change |(F (x+y)+F (x-y))-2*(F x+F y)|≤D+6*C
  rcases abs_le.mp hxy with ⟨hxy1,hxy2⟩
  rcases abs_le.mp hp with ⟨hp1,hp2⟩
  rcases abs_le.mp hm with ⟨hm1,hm2⟩
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases abs_le.mp hy with ⟨hy1,hy2⟩
  apply abs_le.mpr
  constructor <;> linarith

private theorem qdefect_double (x y:A) :
  qdefect F (x+x) (y+y) = 4*qdefect F x y := by
  have he1:(x+x)+(y+y)=(x+y)+(x+y) := by abel
  have he2:(x+x)-(y+y)=(x-y)+(x-y) := by abel
  change F ((x+x)+(y+y))+F ((x+x)-(y+y))-
      2*(F (x+x)+F (y+y)) = 4*(F (x+y)+F (x-y)-2*(F x+F y))
  rw [he1,he2,hfour (x+y),hfour (x-y),hfour x,hfour y]
  ring

private def pairDouble (xy:A×A) : A×A :=
  (xy.1+xy.1,xy.2+xy.2)

private theorem qdefect_iterate (x y:A) (n:ℕ) :
   qdefect F (((pairDouble:A×A→A×A)^[n]) (x,y)).1
       (((pairDouble:A×A→A×A)^[n]) (x,y)).2 =
       (4:ℝ)^n*qdefect F x y := by
  induction n with
  | zero => simp [pairDouble]
  | succ n ih =>
      rw [Function.iterate_succ_apply' pairDouble n (x,y)]
      dsimp only [pairDouble]
      rw [qdefect_double h F C D herr happ hfour,ih,pow_succ]
      ring

theorem exact_quadratic_parallelogram (x y:A) :
  F (x+y)+F (x-y)=2*(F x+F y) := by
  let E:ℝ:=qdefect F x y
  have hbd (n:ℕ) : |(4:ℝ)^n*E|≤D+6*C := by
    rw [←qdefect_iterate h F C D herr happ hfour x y n]
    exact qdefect_bound h F C D herr happ hfour _ _
  have hE:E=0 := by
    by_contra hz
    have hp : 0 < |E| := abs_pos.mpr hz
    have ht: Tendsto (fun n:ℕ=>(4:ℝ)^n*|E|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).atTop_mul_const hp
    obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop (D+6*C)).exists
    have hh := hbd n
    rw [abs_mul,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<4) n)] at hh
    exact (not_lt_of_ge hh) hn
  dsimp [E,qdefect] at hE
  linarith

#print axioms exact_quadratic_parallelogram
end
end FullBSDNT
