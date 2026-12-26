import Mathlib

/-- Brief section 6 assembly: identities (1) local Haar measure, (2) Mordell-Weil + height,
(3) Selmer-Sha, and the Greenberg-Wiles Euler characteristic of ker psi together give
BSD(E) = BSD(E') with BSD = Omega * Reg * #Sha * prod c_v / #T^2. -/
theorem bsd_quotient_isogeny_invariant
    (Ω Ω' R R' sha sha' c c' t t' Kloc Cloc Kq Kq' Cq Cq' S S' : ℝ)
    (hΩ' : Ω' ≠ 0) (hc' : c' ≠ 0) (hR' : R' ≠ 0) (ht : t ≠ 0) (ht' : t' ≠ 0) (hsha' : sha' ≠ 0)
    (hKloc : Kloc ≠ 0) (hCloc : Cloc ≠ 0) (hKq : Kq ≠ 0) (hKq' : Kq' ≠ 0) (hCq : Cq ≠ 0)
    (hCq' : Cq' ≠ 0) (hS' : S' ≠ 0)
    (h1 : Ω * c / (Ω' * c') = Kloc / Cloc)
    (h2 : (R / t ^ 2) / (R' / t' ^ 2) = (Cq / Kq) / (Cq' / Kq'))
    (h3 : sha / sha' = (S / S') * (Cq' / Cq))
    (hGW : S / S' = (Kq / Kq') * (Cloc / Kloc)) :
    Ω * R * sha * c / t ^ 2 = Ω' * R' * sha' * c' / t' ^ 2 := by
  have e1 : Ω * c = Kloc / Cloc * (Ω' * c') := by
    rw [← h1]; field_simp
  have e2 : R / t ^ 2 = (Cq / Kq) / (Cq' / Kq') * (R' / t' ^ 2) := by
    rw [← h2]; field_simp
  have e3 : sha = (S / S') * (Cq' / Cq) * sha' := by
    rw [← h3]; field_simp
  have key : Ω * R * sha * c / t ^ 2 = (Ω * c) * (R / t ^ 2) * sha := by ring
  rw [key, e1, e2, e3, hGW]
  field_simp

#print axioms bsd_quotient_isogeny_invariant
