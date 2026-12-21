import Neighbor
/-! Change of genuine period basis with determinant ±1 and nonzero scale. -/
namespace BSDClass
open Complex PeriodPair BSDCM
noncomputable section
set_option maxHeartbeats 8000000
theorem lattice_scaled (L M:PeriodPair) (s:ℂ) (a b c d:ℤ)
    (hd:a*d-b*c=1 ∨ a*d-b*c= -1)
    (h1:s*L.ω₁=(a:ℂ)*M.ω₁+(b:ℂ)*M.ω₂)
    (h2:s*L.ω₂=(c:ℂ)*M.ω₁+(d:ℂ)*M.ω₂) (x:ℂ) :
    x∈M.lattice ↔ ∃ y∈L.lattice,s*y=x := by
  constructor
  · intro hx
    obtain ⟨p,q,h⟩:=PeriodPair.mem_lattice.mp hx
    rcases hd with hd|hd
    · let u:=p*d-q*c
      let v:= -p*b+q*a
      refine ⟨(u:ℂ)*L.ω₁+(v:ℂ)*L.ω₂,PeriodPair.mem_lattice.mpr ⟨u,v,rfl⟩,?_⟩
      have hh : (a:ℂ)*d-b*c=1 := by exact_mod_cast hd
      calc
        _ = (u:ℂ)*(s*L.ω₁)+(v:ℂ)*(s*L.ω₂) := by ring
        _ = x := by rw [h1,h2]; dsimp [u,v]; push_cast; linear_combination (p*M.ω₁+q*M.ω₂)*hh+h
    · let u:= -p*d+q*c
      let v:= p*b-q*a
      refine ⟨(u:ℂ)*L.ω₁+(v:ℂ)*L.ω₂,PeriodPair.mem_lattice.mpr ⟨u,v,rfl⟩,?_⟩
      have hh : (a:ℂ)*d-b*c= -1 := by exact_mod_cast hd
      calc
        _ = (u:ℂ)*(s*L.ω₁)+(v:ℂ)*(s*L.ω₂) := by ring
        _ = x := by rw [h1,h2]; dsimp [u,v]; push_cast; linear_combination -(p*M.ω₁+q*M.ω₂)*hh+h
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,q,rfl⟩:=PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨p*a+q*c,p*b+q*d,?_⟩
    push_cast
    calc
      _ = (p:ℂ)*((a:ℂ)*M.ω₁+(b:ℂ)*M.ω₂)+(q:ℂ)*((c:ℂ)*M.ω₁+(d:ℂ)*M.ω₂) := by ring
      _ = _ := by rw [←h1,←h2]; ring
def scaledEquiv (L M:PeriodPair) (s:ℂ) (hs:s≠0)
    (he:∀ x:ℂ,x∈M.lattice ↔ ∃ y∈L.lattice,s*y=x) : L.lattice ≃ M.lattice :=
  Equiv.ofBijective (fun y=>⟨s*(y:ℂ),(he _).mpr ⟨y,y.property,rfl⟩⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact mul_left_cancel₀ hs (congrArg Subtype.val h)
    · intro x
      obtain ⟨y,hy,h⟩:=(he _).mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext h⟩)
theorem G_homothety (L M:PeriodPair) (s:ℂ) (hs:s≠0)
    (he:∀ x:ℂ,x∈M.lattice ↔ ∃ y∈L.lattice,s*y=x) (n:ℕ) :
    M.G n=(s^n)⁻¹*L.G n := by
  unfold PeriodPair.G
  rw [←(scaledEquiv L M s hs he).tsum_eq (fun l:M.lattice=>((l:ℂ)^n)⁻¹),←tsum_mul_left]
  apply tsum_congr
  intro l
  change ((s*(l:ℂ))^n)⁻¹=(s^n)⁻¹*((l:ℂ)^n)⁻¹
  rw [mul_pow,mul_inv_rev,mul_comm]
theorem j_homothety (L M:PeriodPair) (s:ℂ) (hs:s≠0)
    (he:∀ x:ℂ,x∈M.lattice ↔ ∃ y∈L.lattice,s*y=x) : j M=j L := by
  have h2 : M.g₂=(s^4)⁻¹*L.g₂ := by unfold PeriodPair.g₂; rw [G_homothety L M s hs he]; ring
  have h3 : M.g₃=(s^6)⁻¹*L.g₃ := by unfold PeriodPair.g₃; rw [G_homothety L M s hs he]; ring
  unfold j
  rw [h2,h3]
  field_simp [hs,disc_ne L,disc_ne M]
  <;> ring
#print axioms lattice_scaled
#print axioms j_homothety
end
end BSDClass
