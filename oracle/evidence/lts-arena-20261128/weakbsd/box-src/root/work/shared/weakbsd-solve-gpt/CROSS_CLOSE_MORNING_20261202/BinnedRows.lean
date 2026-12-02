import BinnedLatticeTerm
namespace CrossCloseLattice
open GPT6CMHistogram GPT6Aux80755Pos Finset
def rowTerm (i j:ℕ) : ℤ := intTerm (-1000+(i:ℤ),-1000+(j:ℤ))
def rowSum (i:ℕ) : ℤ := (List.range 2001).foldl (fun a j => a+rowTerm i j) 0
theorem rowSum_eq (i:ℕ) : rowSum i=∑ j∈range 2001,rowTerm i j := by
  rw [rowSum,←List.foldl_map,←List.sum_eq_foldl,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
def blockSum (start count:ℕ) : ℤ :=
  (List.range count).foldl (fun a j => a+rowSum (start+j)) 0
theorem blockSum_eq (start count:ℕ) : blockSum start count=∑ j∈range count,rowSum (start+j) := by
  rw [blockSum,←List.foldl_map,←List.sum_eq_foldl,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
theorem blockSplit (start n m:ℕ) : blockSum start (n+m)=blockSum start n+blockSum (start+n) m := by
  simp only [blockSum_eq,Finset.sum_range_add,Nat.add_assoc]
theorem lattice_rows : (∑ xy∈cmBox 1000,intTerm xy)=blockSum 0 2001 := by
  rw [cmBox,Finset.sum_product,Int.Icc_eq_finset_map]
  simp only [Finset.sum_map,blockSum_eq,zero_add,rowSum_eq,rowTerm]
  rfl
theorem prefix_lower :
    (blockSum 0 2001:ℝ)/(smallS:ℝ) ≤
    ∑ k∈range 1000000,GPT62AuxTwist.a k*q80755^(k+1)/((k+1:ℕ):ℝ) := by
  rw [prefix_lattice _ _ 1000 (by decide),←lattice_rows,Int.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun xy _ => intTerm_sound xy
#print axioms blockSplit
#print axioms prefix_lower
end CrossCloseLattice
