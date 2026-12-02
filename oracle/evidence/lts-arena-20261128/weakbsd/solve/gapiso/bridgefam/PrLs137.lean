import Mathlib
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace PB
noncomputable section
def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

def chiT137 : List ℤ := [0, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1]
def chi137 (m : ℕ) : ℤ := chiT137.getD (m % 137) 0
def cF137 (m : ℕ) : ℤ := chi137 m * hcF m (Nat.sqrt m)


def Lq137 (k : ℕ) : ℚ := if k = 0 then (1999 : ℚ) else if k = 8 then (-77799111 / 200000 : ℚ) else if k = 12 then (-12872643 / 31250 : ℚ) else if k = 24 then (-167803 / 8000 : ℚ) else if k = 36 then (-4524541 / 250000 : ℚ) else if k = 40 then (-7317111 / 100000 : ℚ) else if k = 44 then (-18143151 / 500000 : ℚ) else if k = 48 then (-35614551 / 1000000 : ℚ) else if k = 52 then (-30400909 / 500000 : ℚ) else if k = 60 then (-1495697 / 50000 : ℚ) else if k = 64 then (-1510923 / 50000 : ℚ) else if k = 72 then (-2760993 / 250000 : ℚ) else if k = 88 then (-270341 / 25000 : ℚ) else if k = 96 then (-3866157 / 250000 : ℚ) else if k = 100 then (-77131 / 50000 : ℚ) else if k = 120 then (-5242303 / 1000000 : ℚ) else if k = 124 then (-1311093 / 250000 : ℚ) else if k = 148 then (-2373 / 625 : ℚ) else if k = 152 then (-739887 / 500000 : ℚ) else if k = 156 then (-309089 / 62500 : ℚ) else if k = 172 then (-16471 / 4000 : ℚ) else if k = 180 then (-48393 / 20000 : ℚ) else if k = 184 then (-124157 / 250000 : ℚ) else if k = 192 then (-372449 / 250000 : ℚ) else if k = 196 then (-49369 / 250000 : ℚ) else if k = 204 then (-17073 / 10000 : ℚ) else if k = 220 then (-486 / 625 : ℚ) else if k = 228 then (-21321 / 12500 : ℚ) else if k = 232 then (-21671 / 15625 : ℚ) else if k = 244 then (-155141 / 250000 : ℚ) else if k = 260 then (-52629 / 50000 : ℚ) else if k = 264 then (-116081 / 125000 : ℚ) else if k = 288 then (-156351 / 500000 : ℚ) else if k = 292 then (-194293 / 250000 : ℚ) else if k = 304 then (-3939 / 10000 : ℚ) else if k = 316 then (-93863 / 250000 : ℚ) else if k = 352 then (-38913 / 100000 : ℚ) else if k = 360 then (-200089 / 1000000 : ℚ) else if k = 364 then (-30327 / 250000 : ℚ) else if k = 376 then (-5379 / 10000 : ℚ) else if k = 388 then (-135677 / 500000 : ℚ) else if k = 400 then (-713 / 50000 : ℚ) else if k = 408 then (-19881 / 500000 : ℚ) else if k = 420 then (-17859 / 100000 : ℚ) else if k = 424 then (-1437 / 125000 : ℚ) else if k = 444 then (-4849 / 50000 : ℚ) else if k = 448 then (-32837 / 500000 : ℚ) else if k = 456 then (-18459 / 100000 : ℚ) else if k = 484 then (-3969 / 31250 : ℚ) else if k = 504 then (-38 / 3125 : ℚ) else if k = 508 then (-2953 / 100000 : ℚ) else if k = 528 then (-58949 / 1000000 : ℚ) else if k = 540 then (-49581 / 500000 : ℚ) else if k = 568 then (-12753 / 250000 : ℚ) else if k = 576 then (-373 / 100000 : ℚ) else if k = 600 then (-1607 / 100000 : ℚ) else if k = 604 then (-17259 / 500000 : ℚ) else if k = 612 then (-5083 / 100000 : ℚ) else if k = 616 then (-1387 / 25000 : ℚ) else if k = 624 then (-26467 / 1000000 : ℚ) else if k = 628 then (-1361 / 250000 : ℚ) else if k = 652 then (-3861 / 125000 : ℚ) else if k = 676 then (-1043 / 500000 : ℚ) else if k = 696 then (-939 / 50000 : ℚ) else if k = 700 then (-919 / 100000 : ℚ) else if k = 708 then (-2649 / 100000 : ℚ) else if k = 724 then (-407 / 50000 : ℚ) else if k = 728 then (-4293 / 200000 : ℚ) else if k = 732 then (-837 / 20000 : ℚ) else if k = 744 then (-5033 / 250000 : ℚ) else if k = 756 then (-6003 / 500000 : ℚ) else if k = 760 then (-247 / 10000 : ℚ) else if k = 764 then (-381 / 50000 : ℚ) else if k = 768 then (-619 / 20000 : ℚ) else if k = 772 then (-2057 / 100000 : ℚ) else if k = 784 then (-3091 / 125000 : ℚ) else if k = 808 then (-61 / 12500 : ℚ) else if k = 820 then (-57 / 2500 : ℚ) else if k = 832 then (-119 / 20000 : ℚ) else if k = 852 then (-437 / 25000 : ℚ) else if k = 856 then (-2697 / 125000 : ℚ) else if k = 864 then (-1157 / 62500 : ℚ) else if k = 900 then (-1029 / 125000 : ℚ) else if k = 904 then (-162 / 15625 : ℚ) else if k = 928 then (-2921 / 250000 : ℚ) else if k = 936 then (-1159 / 125000 : ℚ) else if k = 940 then (-6931 / 500000 : ℚ) else if k = 952 then (-117 / 20000 : ℚ) else if k = 960 then (-6727 / 1000000 : ℚ) else if k = 964 then (-371 / 62500 : ℚ) else if k = 976 then (-31 / 2500 : ℚ) else if k = 980 then (-441 / 125000 : ℚ) else if k = 984 then (-193 / 250000 : ℚ) else if k = 1008 then (-129 / 25000 : ℚ) else if k = 1012 then (-3887 / 500000 : ℚ) else if k = 1016 then (-1743 / 250000 : ℚ) else if k = 1020 then (-891 / 250000 : ℚ) else if k = 1032 then (-231 / 250000 : ℚ) else if k = 1036 then (-151 / 50000 : ℚ) else if k = 1048 then (-143 / 100000 : ℚ) else if k = 1052 then (-189 / 25000 : ℚ) else if k = 1060 then (-837 / 100000 : ℚ) else if k = 1072 then (-8 / 3125 : ℚ) else 0
theorem Lsum137 : ∑ k ∈ Finset.range 1099, Lq137 k = (811458523 / 1000000 : ℚ) := by
  decide +kernel

end
end PB
