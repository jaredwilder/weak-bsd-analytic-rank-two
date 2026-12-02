
/- /solve#3 step 12 (/thinkbigger): hc LIVES IN ℤ[i] - hc n is the sum of Re z over normalized Gaussian
   integers of norm n (the UFD's home), with the map injective and every image normalized of norm n. -/
def toG (ab : ℤ × ℤ) : GaussianInt := ⟨ab.1, ab.2⟩

lemma toG_injective : Function.Injective toG := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toG, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def gaussS (n : ℕ) : Finset GaussianInt := (hcS n).image toG

theorem hc_eq_gauss (n : ℕ) : hc n = (gaussS n).sum (fun z => z.re) := by
  rw [hc_def, gaussS, Finset.sum_image (fun x _ y _ h => toG_injective h)]
  rfl

theorem gaussS_spec {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) :
    Zsqrtd.norm z = n ∧ NormdG z := by
  rw [gaussS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_hcS] at hab
  refine ⟨?_, hab.2⟩
  rw [Zsqrtd.norm_def]
  simp only [toG]
  linear_combination hab.1

#print axioms hc_eq_gauss
#print axioms gaussS_spec
