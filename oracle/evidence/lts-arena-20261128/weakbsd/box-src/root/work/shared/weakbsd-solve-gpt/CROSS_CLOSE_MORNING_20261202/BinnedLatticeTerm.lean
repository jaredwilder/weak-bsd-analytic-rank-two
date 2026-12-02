import TableSound
namespace CrossCloseLattice
open GPT6CMHistogram GPT6Aux80755Pos BSDKernelFixedPoint
def intTerm (xy:ℤ×ℤ) : ℤ :=
  if cmWeight xy=0 then 0 else
  if 0<cmNorm xy ∧ cmNorm xy≤1000000 then
    let n:=cmNorm xy
    let c:=fastChi n*cmWeight xy
    let p:=if 0≤c then tabLo ((n+999)/1000) else tabHi (n/1000)
    c*(p:ℤ)/(n:ℤ)
  else 0

theorem q_antitone (a b:ℕ) (hab:a≤b) : q80755^b ≤ q80755^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg q80755_pos.le _) (pow_le_one₀ q80755_pos.le q80755_lt_one.le)

theorem signed_binned (c:ℤ) (n:ℕ) (hn:0<n ∧ n≤1000000) :
    (((c*((if 0≤c then tabLo ((n+999)/1000) else tabHi (n/1000)):ℕ):ℤ)/(n:ℤ):ℤ):ℝ)/(smallS:ℝ) ≤
      (c:ℝ)*q80755^n/(n:ℝ) := by
  have hs : (0:ℝ)<smallS := by norm_num [smallS]
  have hnn : (0:ℝ)<n := by exact_mod_cast hn.1
  let p:=if 0≤c then tabLo ((n+999)/1000) else tabHi (n/1000)
  change (((c*(p:ℤ)/(n:ℤ):ℤ):ℝ)/(smallS:ℝ)) ≤ _
  calc
    _ ≤ ((c:ℝ)*(p:ℝ)/(n:ℝ))/(smallS:ℝ) :=
      div_le_div_of_nonneg_right (signed_floor_sound c p n hn.1) hs.le
    _ = (c:ℝ)*((p:ℝ)/(smallS:ℝ))/(n:ℝ) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hnn.le
      by_cases hc:0≤c
      · have hb := (table_bounds ((n+999)/1000) (by omega)).1
        have hidx : n≤1000*((n+999)/1000) := by omega
        have hp : (p:ℝ)/(smallS:ℝ) ≤ q80755^n := by
          simp only [p,if_pos hc]
          exact hb.trans (q_antitone _ _ hidx)
        exact mul_le_mul_of_nonneg_left hp (by exact_mod_cast hc)
      · have hb := (table_bounds (n/1000) (by omega)).2
        have hidx : 1000*(n/1000)≤n := by omega
        have hp : q80755^n ≤ (p:ℝ)/(smallS:ℝ) := by
          simp only [p,if_neg hc]
          exact (q_antitone _ _ hidx).trans hb
        exact mul_le_mul_of_nonpos_left hp (by exact_mod_cast le_of_not_ge hc)

theorem intTerm_sound (xy:ℤ×ℤ) :
    (intTerm xy:ℝ)/(smallS:ℝ) ≤ contribution q80755 1000000 xy := by
  by_cases hw:cmWeight xy=0
  · simp [intTerm,hw,contribution,weight]
  by_cases hn:0<cmNorm xy ∧ cmNorm xy≤1000000
  · simp only [intTerm,if_neg hw,if_pos hn,contribution,weight,←fastChi_correct]
    exact signed_binned _ _ hn
  · simp [intTerm,hw,hn,contribution]

#print axioms intTerm_sound
end CrossCloseLattice
