import AffinePrimitive
namespace BSDTwist
open Complex
noncomputable section
set_option maxHeartbeats 8000000
def GP (x:ℂ) : Prop := ∃ u v:ℤ, x=((u:ℂ)+(v:ℂ)*I)*P
theorem gp_zero : GP 0 := ⟨0,0,by simp⟩
theorem gp_P : GP P := ⟨1,0,by simp⟩
theorem gp_add {x y:ℂ} (hx:GP x) (hy:GP y) : GP (x+y) := by
  obtain ⟨a,b,rfl⟩:=hx
  obtain ⟨c,d,rfl⟩:=hy
  exact ⟨a+c,b+d,by push_cast; ring⟩
theorem gp_neg {x:ℂ} (hx:GP x) : GP (-x) := by
  obtain ⟨a,b,rfl⟩:=hx
  exact ⟨-a,-b,by push_cast; ring⟩
theorem gp_I {x:ℂ} (hx:GP x) : GP (I*x) := by
  obtain ⟨a,b,rfl⟩:=hx
  exact ⟨-b,a,by push_cast; ring_nf; rw [I_sq]; ring⟩
theorem gp_zpow (k:ℤ) {x:ℂ} (hx:GP x) : GP (I^k*x) := by
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ k ih => rw [zpow_add_one₀ I_ne_zero, mul_comm (I^(k:ℤ)) I,mul_assoc]; exact gp_I ih
  | pred k ih => rw [zpow_sub_one₀ I_ne_zero,inv_I,mul_comm (I^(-(k:ℤ))) (-I),mul_assoc,neg_mul]; exact gp_neg (gp_I ih)
theorem G_Tinv (z:ℂ) (hz:0<z.im) : G (z-1)= -I*G z := by
  have H := G_T (z-1) (by simpa using hz)
  rw [sub_add_cancel] at H
  calc G (z-1) = (-I)*(I*G (z-1)) := by rw [←mul_assoc,neg_mul,I_mul_I]; ring
       _ = -I*G z := by rw [←H]
theorem G_Linv (z:ℂ) (hz:0<z.im) : G (z/(-2*z+1))=I*G z-I*P := by
  have hd : -2*z+1≠0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0<(z/(-2*z+1)).im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := G_L _ hw
  have he : z/(-2*z+1)/(2*(z/(-2*z+1))+1)=z := by
    have he : 2*(z/(-2*z+1))+1=1/(-2*z+1) := by
      apply (eq_div_iff hd).2
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hd]
      ring
    rw [he,div_div_eq_mul_div,div_one]
    exact div_mul_cancel₀ _ hd
  rw [he] at H
  calc G (z/(-2*z+1)) = I*((-I)*G (z/(-2*z+1))+P)-I*P := by ring_nf; rw [I_sq]; ring
       _ = I*G z-I*P := by rw [←H]
theorem G_add_int (z:ℂ) (hz:0<z.im) (k:ℤ) : G (z+k)=I^k*G z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show z+((↑(k:ℤ)+1:ℤ):ℂ)=(z+(k:ℤ))+1 by push_cast; ring,G_T _ (by simpa using hz),ih,zpow_add_one₀ I_ne_zero]
    ring
  | pred k ih =>
    rw [show z+((-(k:ℤ)-1:ℤ):ℂ)=(z+(-(k:ℤ):ℤ))-1 by push_cast; ring,G_Tinv _ (by simpa using hz),ih,zpow_sub_one₀ I_ne_zero,inv_I]
    ring
abbrev AL (a b h d:ℤ) : Prop := ∃ q:ℂ, GP q ∧ ∀ z:ℂ,0<z.im →
  G ((a*z+b)/(((2*h:ℤ):ℂ)*z+d))=I^(a*(b-h))*G z+q
theorem A_stepTp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : AL a (b - a) h (d - 2 * h)) : AL a b h d := by
  obtain ⟨q,hq,hL⟩:=hL
  refine ⟨q, hq, ?_⟩
  intro z hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have H := hL (z + 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z + 1) + ((b - a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z + 1) + ((d - 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b - a) - h)) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_plus _ _ _ _ (zc a b h d hdet)
  rw [e1,H,G_T z hz,ex]
  ring

theorem A_stepTm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : AL a (b + a) h (d + 2 * h)) : AL a b h d := by
  obtain ⟨q,hq,hL⟩:=hL
  refine ⟨q, hq, ?_⟩
  intro z hz
  have hz1 : 0 < (z - 1).im := by simpa using hz
  have H := hL (z - 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z - 1) + ((b + a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z - 1) + ((d + 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b + a) - h)) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_minus _ _ _ _ (zc a b h d hdet)
  rw [e1,H,G_Tinv z hz,ex]
  ring

theorem A_stepLp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : AL (a - 2 * b) b (h - d) d) : AL a b h d := by
  obtain ⟨q,hq,hL⟩:=hL
  refine ⟨I^((a-2*b)*(b-(h-d)))*P+q, gp_add (gp_zpow _ gp_P) hq, ?_⟩
  intro z hz
  have hp : (2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (2 * z + 1)).im := by
    have := mob_im_pos 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (2 * z + 1) * (2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) * (2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) - 2 * b) * hzp
  have hD : (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) * (2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) - d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) /
      (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a - 2 * b) * (b - (h - d))) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_plus _ _ _ _ (zc a b h d hdet)
  rw [e1,H,G_L z hz,ex]
  ring

theorem A_stepLm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : AL (a + 2 * b) b (h + d) d) : AL a b h d := by
  obtain ⟨q,hq,hL⟩:=hL
  refine ⟨-(I^((a+2*b)*(b-(h+d)))* (I*P))+q, gp_add (gp_neg (gp_zpow _ (gp_I gp_P))) hq, ?_⟩
  intro z hz
  have hp : (-2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (-2 * z + 1)).im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (-2 * z + 1) * (-2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) * (-2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) + 2 * b) * hzp
  have hD : (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) * (-2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) + d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) /
      (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a + 2 * b) * (b - (h + d))) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_minus _ _ _ _ (zc a b h d hdet)
  rw [e1,H,G_Linv z hz,ex]
  ring

theorem A_lawG_base (a b d : ℤ) (hdet : a * d - b * (2 * 0) = 1) : AL a b 0 d := by
  have had : a * d = 1 := by simpa using hdet
  refine ⟨0,gp_zero,?_⟩
  intro z hz
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (((1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((1 : ℤ) : ℂ)) = z + (b : ℂ) := by
      push_cast; ring
    rw [e, G_add_int _ hz, show (1 : ℤ) * (b - 0) = b by ring]
    push_cast
    ring
  · have e : (((-1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((-1 : ℤ) : ℂ))
        = z + ((-b : ℤ) : ℂ) := by
      push_cast; ring
    rw [e, G_add_int _ hz, show (-1 : ℤ) * (b - 0) = -b by ring]
    push_cast
    ring

theorem A_lawG_all (n : ℕ) : ∀ a b h d : ℤ, a * d - b * (2 * h) = 1 →
    h.natAbs + d.natAbs ≤ n → AL a b h d := by
  induction n with
  | zero =>
    intro a b h d hdet hn
    have h0 : h = 0 := by omega
    subst h0
    exact A_lawG_base a b d hdet
  | succ n ih =>
    intro a b h d hdet hn
    rcases eq_or_ne h 0 with h0 | h0
    · subst h0
      exact A_lawG_base a b d hdet
    have hd0 : d ≠ 0 := by
      rintro rfl
      have : (1 : ℤ) = 2 * (-(b * h)) := by linear_combination -hdet
      generalize b * h = k at this
      omega
    rcases lt_or_gt_of_ne h0 with hh | hh <;> rcases lt_or_gt_of_ne hd0 with hd | hd
    · -- h < 0, d < 0
      by_cases hc : d < h
      · exact A_stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact A_stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))
    · -- h < 0, d > 0
      by_cases hc : -h < d
      · exact A_stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact A_stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d < 0
      by_cases hc : h < -d
      · exact A_stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact A_stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d > 0
      by_cases hc : h < d
      · exact A_stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact A_stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))


#print axioms A_lawG_all
end
end BSDTwist
