import E2605FourTermNegative
/-! Genuine first 17 E2605 L-series coefficients, via the actual
squarefree CM-twist identity, Jacobi symbol and finite lattice sums.
Every step checked in the kernel; not a full BSD proof. -/
namespace GPT6FixedPoint
open FearlessSquarefreeAnalytic
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

def expected17 (n : ℕ) : ℤ :=
  if n=1 then 1 else if n=9 then -3 else
  if n=13 then -6 else if n=17 then 2 else 0

theorem E2605_first_17_coefficients
    (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 17) :
    (W 2605).LFunction n = expected17 n := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) n (by omega)
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [E32_LFunction_eq_hc] at h
  rcases hn with ⟨hl,hu⟩
  interval_cases n
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 1 = 1 := by
      change jacobiSym (1:ℤ) 2605 = 1
      norm_num
    have hhc : hc 1 = 1 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 2 = -1 := by
      change jacobiSym (2:ℤ) 2605 = -1
      norm_num
    have hhc : hc 2 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 3 = 1 := by
      change jacobiSym (3:ℤ) 2605 = 1
      norm_num
    have hhc : hc 3 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 4 = 1 := by
      change jacobiSym (4:ℤ) 2605 = 1
      norm_num
    have hhc : hc 4 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 5 = 0 := by
      change jacobiSym (5:ℤ) 2605 = 0
      norm_num
    have hhc : hc 5 = -2 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 6 = -1 := by
      change jacobiSym (6:ℤ) 2605 = -1
      norm_num
    have hhc : hc 6 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 7 = 1 := by
      change jacobiSym (7:ℤ) 2605 = 1
      norm_num
    have hhc : hc 7 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 8 = -1 := by
      change jacobiSym (8:ℤ) 2605 = -1
      norm_num
    have hhc : hc 8 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 9 = 1 := by
      change jacobiSym (9:ℤ) 2605 = 1
      norm_num
    have hhc : hc 9 = -3 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 10 = 0 := by
      change jacobiSym (10:ℤ) 2605 = 0
      norm_num
    have hhc : hc 10 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 11 = 1 := by
      change jacobiSym (11:ℤ) 2605 = 1
      norm_num
    have hhc : hc 11 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 12 = 1 := by
      change jacobiSym (12:ℤ) 2605 = 1
      norm_num
    have hhc : hc 12 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 13 = -1 := by
      change jacobiSym (13:ℤ) 2605 = -1
      norm_num
    have hhc : hc 13 = 6 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 14 = -1 := by
      change jacobiSym (14:ℤ) 2605 = -1
      norm_num
    have hhc : hc 14 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 15 = 0 := by
      change jacobiSym (15:ℤ) 2605 = 0
      norm_num
    have hhc : hc 15 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 16 = 1 := by
      change jacobiSym (16:ℤ) 2605 = 1
      norm_num
    have hhc : hc 16 = 0 := by decide
    simpa [expected17, hchi, hhc] using h
  · have hchi : (FearlessSquarefreeCoeff.χJ 2605) 17 = 1 := by
      change jacobiSym (17:ℤ) 2605 = 1
      norm_num
    have hhc : hc 17 = 2 := by decide
    simpa [expected17, hchi, hhc] using h

#print axioms E2605_first_17_coefficients
end GPT6FixedPoint
