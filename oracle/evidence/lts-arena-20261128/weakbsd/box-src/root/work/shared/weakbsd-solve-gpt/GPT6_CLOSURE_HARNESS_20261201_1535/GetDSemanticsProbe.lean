import Mathlib
example (A : Array ℤ) (i n : ℕ) (v : ℤ) (hn : n < A.size) :
  (A.setIfInBounds i v).getD n 0 = (if i = n then v else A.getD n 0) := by
  have h := Array.getElem_setIfInBounds (xs:=A) (i:=i) (a:=v) (j:=n) hn
  simpa [Array.getD, Array.size_setIfInBounds, hn] using h
