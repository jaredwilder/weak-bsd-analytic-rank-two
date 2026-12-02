import json
d=json.load(open("cert41.json",encoding="utf-8"))
exec(open("gen41.py",encoding="utf-8").read().split("paths=[")[0])  # defs only (S,U,U2)
paths,x=d["paths"],d["x"]
rows=[[u,S[u]] for u in range(48)]+[[u,U[u],U2[u]] for u in range(48)]
L=[]
A=L.append
A("""import ClaudeE34FareyChecks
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

def FareyPath41 : Fin 41 → List FareyEdge := ![""")
ps=[]
for p in paths:
    ps.append("  ["+", ".join("⟨%d, %d, %d, %d, %d⟩"%tuple(e) for e in p)+"]")
A(",\n".join(ps)+"\n]\n")
A("def row41 : Fin 96 → List Vertex := ![\n"+",\n".join("  ["+", ".join(map(str,r))+"]" for r in rows)+"\n]\n")
A("def coef41 : Fin 96 → ℤ := ![\n  "+", ".join(map(str,x))+"\n]\n")
A("""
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
""")
open("E41Chi41Farey.lean","w",encoding="utf-8",newline="\n").write("".join(L))
print("ok")
