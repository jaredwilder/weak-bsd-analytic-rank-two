import SquareConj
namespace BSDReal
open Complex FearlessGeometry
noncomputable section
set_option maxHeartbeats 6000000
abbrev s := scale 2605 (by decide)
theorem fourth_root_ratio : (s/(cj s))^4=1 := by
  have hs := scale_spec 2605 (by decide)
  have hc := congrArg cj hs
  simp only [map_mul,map_pow,map_natCast,g2_conj] at hc
  rw [show cj (4:ℂ)=4 from map_natCast cj 4] at hc
  have h4 : s^4=(cj s)^4 := mul_right_cancel₀ square_g2_ne (hs.trans hc.symm)
  rw [div_pow,h4,div_self (pow_ne_zero _ (by exact (map_ne_zero cj).mpr (scale_ne 2605 (by decide))))]
theorem fourth_roots (u:ℂ) (h:u^4=1) : u=1 ∨ u= -1 ∨ u=I ∨ u= -I := by
  have h' : (u^2)^2=1 := by rw [←pow_mul]; exact h
  rcases sq_eq_one_iff.mp h' with h1|h1
  · rcases sq_eq_one_iff.mp h1 with h2|h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
  · have H : u^2=I^2 := h1.trans I_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h2|h2
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))
theorem lattice_unit (u x:ℂ) (hu:u^4=1) (hx:x∈square.lattice) : u*x∈square.lattice := by
  rcases fourth_roots u hu with rfl|rfl|rfl|rfl
  · simpa using hx
  · simpa using neg_mem hx
  · exact mulI_mem x hx
  · rw [neg_mul]; exact neg_mem (mulI_mem x hx)
theorem scaled_conj (x:ℂ) (hx:s*x∈square.lattice) : s*cj x∈square.lattice := by
  have h := lattice_conj _ hx
  rw [map_mul] at h
  have hh := lattice_unit (s/cj s) _ fourth_root_ratio h
  have hne : cj s≠0 := (map_ne_zero cj).mpr (scale_ne 2605 (by decide))
  rw [←mul_assoc,div_mul_cancel₀ _ hne] at hh
  exact hh
def periodOK (m:ℂ) : Prop :=
  ∀ a b c d:ℤ, a*d-b*c=1 → (217152800:ℤ)∣c → ∀ z:ℂ,0<z.im →
  s*m*(qlog BSDTwist.E ((a*z+b)/(c*z+d))-qlog BSDTwist.E z)∈square.lattice
theorem exists_periodOK : ∃ m:ℂ,m≠0 ∧ periodOK m := by
  obtain ⟨m,hm,hscale⟩:=BSDTwist.exists_scale
  exact ⟨m,hm,fun a b c d hd hc z hz=>hscale _ (BSDTwist.actual_qlog_period a b c d hd hc z hz)⟩
theorem periodOK_add {m k:ℂ} (hm:periodOK m) (hk:periodOK k) : periodOK (m+k) := by
  intro a b c d hd hc z hz
  have H := add_mem (hm a b c d hd hc z hz) (hk a b c d hd hc z hz)
  convert H using 1
  ring
theorem periodOK_neg {m:ℂ} (hm:periodOK m) : periodOK (-m) := by
  intro a b c d hd hc z hz
  have H := neg_mem (hm a b c d hd hc z hz)
  convert H using 1
  ring
theorem periodOK_I {m:ℂ} (hm:periodOK m) : periodOK (I*m) := by
  intro a b c d hd hc z hz
  have H := mulI_mem _ (hm a b c d hd hc z hz)
  convert H using 1
  ring
theorem periodOK_conj {m:ℂ} (hm:periodOK m) : periodOK (cj m) := by
  intro a b c d hd hc z hz
  have hz' : 0<(-cj z).im := by simpa using hz
  have H := hm a (-b) (-c) d (by simpa using hd) (dvd_neg.mpr hc) (-cj z) hz'
  have he : ((a:ℂ)*(-cj z)+((-b:ℤ):ℂ))/(((-c:ℤ):ℂ)*(-cj z)+d)
    = -cj (((a:ℂ)*z+b)/((c:ℂ)*z+d)) := by
    rw [map_div₀,map_add,map_add,map_mul,map_mul]
    simp only [map_intCast,Int.cast_neg,neg_mul,mul_neg,neg_neg,←neg_add,neg_div]
  rw [he,qlog_conj,qlog_conj] at H
  rw [mul_assoc] at H
  have H' := scaled_conj _ H
  rw [map_mul,map_sub,conj_conj,conj_conj] at H'
  simpa only [conj_conj,mul_assoc] using H'
theorem exists_real_scale : ∃ m:ℂ,m≠0 ∧ cj m=m ∧ periodOK m := by
  obtain ⟨m,hm,h⟩:=exists_periodOK
  have hc := periodOK_conj h
  by_cases hn : m+cj m=0
  · have hh : m + -cj m≠0 := by
      intro hh
      have h0 : 2*m=0 := by linear_combination hn+hh
      exact hm ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    refine ⟨I*(m + -cj m),mul_ne_zero I_ne_zero hh,?_,periodOK_I (periodOK_add h (periodOK_neg hc))⟩
    rw [map_mul,map_add,map_neg,conj_I,conj_conj]
    ring
  · exact ⟨m+cj m,hn,by rw [map_add,conj_conj,add_comm],periodOK_add h hc⟩
#print axioms fourth_root_ratio
#print axioms scaled_conj
#print axioms periodOK_conj
#print axioms exists_real_scale
end
end BSDReal
