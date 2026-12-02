import ClaudeE34FareyChecks
import Mathlib
/-!
E41 = twist of E32 by chi41 (Legendre symbol mod 41). Exact level-32 Farey
(continued-fraction) paths infinity -> 0 -> a/41, chi41-weighted, shown to be
an explicit integer combination of the 48 S-rows and 48 U-rows of P1(Z/32Z).
Reuses the Claude E34 Vertex / Sidx / Uidx / U2idx / canonicalProjectiveNat.
-/
namespace E41Farey
open E34ManinCertificate
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def chi41 (a:Nat) : ℤ :=
  if a % 41 = 0 then 0 else if a^20 % 41 = 1 then 1 else -1

def FareyPath41 : Fin 41 → List FareyEdge := ![  [],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 41, 1, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 20, 1, 43⟩, ⟨2, -1, 41, -20, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 13, 1, 6⟩, ⟨1, -1, 14, -13, 35⟩, ⟨3, 1, 41, 14, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 10, 1, 39⟩, ⟨4, -1, 41, -10, 7⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 8, 1, 45⟩, ⟨5, -1, 41, -8, 25⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 6, 1, 38⟩, ⟨1, -1, 7, -6, 23⟩, ⟨6, 1, 41, 7, 16⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨1, -1, 6, -5, 37⟩, ⟨7, 1, 41, 6, 23⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨8, -1, 41, -5, 4⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨1, -1, 5, -4, 13⟩, ⟨2, 1, 9, 5, 30⟩, ⟨9, -2, 41, -9, 32⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨10, -1, 41, -4, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨3, 1, 11, 4, 13⟩, ⟨4, -3, 15, -11, 28⟩, ⟨11, 4, 41, 15, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨2, -1, 7, -3, 28⟩, ⟨5, 2, 17, 7, 24⟩, ⟨12, -5, 41, -17, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨6, -1, 19, -3, 16⟩, ⟨13, 6, 41, 19, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨14, 1, 41, 3, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨3, 1, 8, 3, 46⟩, ⟨4, -3, 11, -8, 9⟩, ⟨15, 4, 41, 11, 20⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨2, 1, 5, 3, 8⟩, ⟨7, -2, 18, -5, 34⟩, ⟨16, 7, 41, 18, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨2, -1, 5, -2, 7⟩, ⟨5, 2, 12, 5, 44⟩, ⟨17, -5, 41, -12, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨3, -1, 7, -2, 19⟩, ⟨4, 3, 9, 7, 16⟩, ⟨7, -4, 16, -9, 47⟩, ⟨18, 7, 41, 16, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨6, -1, 13, -2, 23⟩, ⟨19, 6, 41, 13, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨20, -1, 41, -2, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨21, 1, 41, 2, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨7, 1, 13, 2, 11⟩, ⟨22, -7, 41, -13, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨4, 1, 7, 2, 15⟩, ⟨5, -4, 9, -7, 18⟩, ⟨9, 5, 16, 9, 47⟩, ⟨23, -9, 41, -16, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨3, 1, 5, 2, 27⟩, ⟨7, -3, 12, -5, 41⟩, ⟨24, 7, 41, 12, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨3, -2, 5, -3, 26⟩, ⟨11, 3, 18, 5, 39⟩, ⟨25, -11, 41, -18, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨5, -2, 8, -3, 45⟩, ⟨7, 5, 11, 8, 25⟩, ⟨26, -7, 41, -11, 14⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨27, -2, 41, -3, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨13, 2, 19, 3, 18⟩, ⟨28, -13, 41, -19, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨5, 2, 7, 3, 6⟩, ⟨12, -5, 17, -7, 10⟩, ⟨29, 12, 41, 17, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨8, -3, 11, -4, 21⟩, ⟨11, 8, 15, 11, 6⟩, ⟨30, -11, 41, -15, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨31, 3, 41, 4, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨4, 3, 5, 4, 21⟩, ⟨7, -4, 9, -5, 4⟩, ⟨32, 7, 41, 9, 2⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨33, 4, 41, 5, 30⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨5, 4, 6, 5, 36⟩, ⟨34, -5, 41, -6, 11⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨5, -1, 6, -1, 35⟩, ⟨6, 5, 7, 6, 11⟩, ⟨35, -6, 41, -7, 18⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨7, -1, 8, -1, 46⟩, ⟨36, 7, 41, 8, 9⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨9, -1, 10, -1, 34⟩, ⟨37, 9, 41, 10, 27⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨12, -1, 13, -1, 28⟩, ⟨13, 12, 14, 13, 38⟩, ⟨38, -13, 41, -14, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨19, -1, 20, -1, 42⟩, ⟨39, 19, 41, 20, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨40, -1, 41, -1, 8⟩]
]
def row41 : Fin 96 → List Vertex := ![
  [0, 1],
  [1, 0],
  [2, 32],
  [3, 40],
  [4, 22],
  [5, 44],
  [6, 20],
  [7, 35],
  [8, 10],
  [9, 46],
  [10, 8],
  [11, 34],
  [12, 30],
  [13, 43],
  [14, 28],
  [15, 37],
  [16, 18],
  [17, 47],
  [18, 16],
  [19, 36],
  [20, 6],
  [21, 42],
  [22, 4],
  [23, 39],
  [24, 26],
  [25, 45],
  [26, 24],
  [27, 38],
  [28, 14],
  [29, 41],
  [30, 12],
  [31, 33],
  [32, 2],
  [33, 31],
  [34, 11],
  [35, 7],
  [36, 19],
  [37, 15],
  [38, 27],
  [39, 23],
  [40, 3],
  [41, 29],
  [42, 21],
  [43, 13],
  [44, 5],
  [45, 25],
  [46, 9],
  [47, 17],
  [0, 2, 1],
  [1, 0, 2],
  [2, 1, 0],
  [3, 33, 32],
  [4, 23, 40],
  [5, 42, 22],
  [6, 21, 44],
  [7, 36, 20],
  [8, 11, 35],
  [9, 46, 10],
  [10, 9, 46],
  [11, 35, 8],
  [12, 31, 34],
  [13, 41, 30],
  [14, 29, 43],
  [15, 38, 28],
  [16, 19, 37],
  [17, 47, 18],
  [18, 17, 47],
  [19, 37, 16],
  [20, 7, 36],
  [21, 44, 6],
  [22, 5, 42],
  [23, 40, 4],
  [24, 27, 39],
  [25, 45, 26],
  [26, 25, 45],
  [27, 39, 24],
  [28, 15, 38],
  [29, 43, 14],
  [30, 13, 41],
  [31, 34, 12],
  [32, 3, 33],
  [33, 32, 3],
  [34, 12, 31],
  [35, 8, 11],
  [36, 20, 7],
  [37, 16, 19],
  [38, 28, 15],
  [39, 24, 27],
  [40, 4, 23],
  [41, 30, 13],
  [42, 22, 5],
  [43, 14, 29],
  [44, 6, 21],
  [45, 26, 25],
  [46, 10, 9],
  [47, 18, 17]
]
def coef41 : Fin 96 → ℤ := ![
  -10, 0, -11, -10, -13, -18, -12, -13, -17, -20, 0, -11, -5, -3, -2, -9, -9, -12, 0, -12, 0, -17, 0, -7, -2, 0, 0, -5, 0, -4, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 10, 11, 17, 17, 13, 15, 20, 0, 0, 9, 3, 3, 7, 10, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def pathValid41 (a: Fin 41) : Bool :=
  if chi41 a.val = 0 then true
  else match pathWalk (1,0) (FareyPath41 a) with
    | none => false
    | some z => decide (z.1*41 = (a.val:ℤ)*z.2 ∧ z.2 ≠ 0)

def bottomValid41 (a:Fin 41) : Bool :=
  (FareyPath41 a).all (fun e =>
    decide (projectiveVertices e.idx =
       canonicalProjectiveNat ((e.c%32).toNat) ((e.d%32).toNat)))

theorem every41PathValid : (List.finRange 41).all pathValid41 = true := by
  decide +kernel

theorem every41EdgeBottomValid : (List.finRange 41).all bottomValid41 = true := by
  decide +kernel

theorem row41_is_S_or_U (r:Fin 96) :
  row41 r = if h : r.val < 48 then [⟨r.val,h⟩, Sidx ⟨r.val,h⟩]
    else [⟨r.val-48,by omega⟩, Uidx ⟨r.val-48,by omega⟩, U2idx ⟨r.val-48,by omega⟩] := by
  fin_cases r <;> decide +kernel

def weighted41 (v:Vertex) : ℤ :=
  -(∑ a:Fin 41, chi41 a.val * ((FareyPath41 a).countP (fun e=>e.idx=v):ℤ))

theorem weighted41_certificate_all :
  (List.finRange 48).all (fun v => decide (weighted41 v =
     ∑ r:Fin 96, coef41 r * ((row41 r).count v:ℤ))) = true := by
  decide +kernel

theorem weighted41_certificate (v:Vertex) :
  weighted41 v = ∑ r:Fin 96, coef41 r * ((row41 r).count v:ℤ) := by
  have hv := (List.all_eq_true.mp weighted41_certificate_all) v (List.mem_finRange v)
  simpa only [decide_eq_true_eq] using hv

noncomputable section
variable {A:Type*} [AddCommGroup A]

noncomputable def chi41FareySum (M:Vertex→A) : A :=
  ∑ a:Fin 41, chi41 a.val • (-((FareyPath41 a).map (fun e=>M e.idx)).sum)

private theorem list_sum_count (M:Vertex→A) (l:List FareyEdge):
 ((l.map (fun e=>M e.idx)).sum) =
   ∑ v:Vertex, ((l.countP (fun e=>e.idx=v):ℤ)) • M v := by
 induction l with
 | nil => simp
 | cons e t ih =>
   simp only [List.map_cons,List.sum_cons,List.countP_cons]
   simp_rw [Nat.cast_add,add_zsmul]
   rw [Finset.sum_add_distrib,←ih]
   have h : (∑v:Vertex, ((if decide (e.idx=v) = true then 1 else 0 : ℕ):ℤ) • M v) = M e.idx := by
      simp
   rw [h]
   abel

private theorem vlist_count (M:Vertex→A) (r:List Vertex) :
  (∑ v:Vertex, ((r.count v:ℕ):ℤ) • M v) = (r.map M).sum := by
  induction r with
  | nil => simp
  | cons h t ih =>
      simp only [List.count_cons, List.map_cons,List.sum_cons]
      simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      simp_rw [add_zsmul]
      rw [Finset.sum_add_distrib,ih]
      simp <;> abel

private theorem sum_eq_weighted (M:Vertex→A) :
  chi41FareySum M = ∑ v:Vertex, weighted41 v • M v := by
 unfold chi41FareySum
 calc
   (∑ a:Fin 41, chi41 a.val • -((FareyPath41 a).map (fun e=>M e.idx)).sum) =
   (∑ a:Fin 41, ∑ v:Vertex, (-chi41 a.val *
     ((FareyPath41 a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       apply Finset.sum_congr rfl
       intro a ha
       rw [list_sum_count]
       rw [←Finset.sum_neg_distrib]
       rw [Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro v hv
       simp only [zsmul_neg,neg_zsmul,mul_zsmul]
   _ = (∑ v:Vertex, (∑ a:Fin 41,
       -chi41 a.val * ((FareyPath41 a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro v hv
       rw [Finset.sum_smul]
   _ = ∑ v:Vertex, weighted41 v • M v := by
       apply Finset.sum_congr rfl
       intro v hv
       unfold weighted41
       rw [←Finset.sum_neg_distrib]
       congr 1
       apply Finset.sum_congr rfl
       intro a ha
       ring

theorem true_E41_chi41_Farey_vanish
 (M:Vertex→A)
 (hS:∀v:Vertex,M v+M (Sidx v)=0)
 (hU:∀v:Vertex,M v+M (Uidx v)+M (U2idx v)=0) :
 chi41FareySum M = 0 := by
  rw [sum_eq_weighted]
  calc
   (∑ v:Vertex, weighted41 v • M v) =
      ∑ v:Vertex, (∑ r:Fin 96, coef41 r * ((row41 r).count v:ℤ)) • M v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [weighted41_certificate]
   _ = ∑ r:Fin 96, coef41 r • ((row41 r).map M).sum := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        simp_rw [mul_zsmul]
        rw [←Finset.smul_sum]
        congr 1
        exact vlist_count M (row41 r)
   _ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hr : ((row41 r).map M).sum = 0 := by
        rw [row41_is_S_or_U]
        split_ifs with h
        · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            add_zero] using hS ⟨r.val,h⟩
        · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            add_zero,add_assoc] using hU ⟨r.val-48,by omega⟩
      rw [hr]
      simp

#print axioms every41PathValid
#print axioms every41EdgeBottomValid
#print axioms weighted41_certificate_all
#print axioms true_E41_chi41_Farey_vanish
end
end E41Farey
