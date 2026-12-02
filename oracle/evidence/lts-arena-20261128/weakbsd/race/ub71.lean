import Mathlib
/-! /solve#6 step 19 GENERAL shot at GAP B2.1 (the 2-descent homomorphism), over EVERY field K and every
congruent-type curve y² = x³ − n²x: the descent map x ↦ ([x], [x − n]) in (K*/K*²)² is additive on
every generic chord. One theorem for all K, all n. -/

namespace GenDescent
open Classical

abbrev Q2 (K : Type*) [Field K] := Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)

noncomputable def sq {K : Type*} [Field K] (q : K) : Q2 K :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

variable {K : Type*} [Field K]

theorem sq_mul (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : K) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : K) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

theorem sq_chord (a b c s : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have ea := sq_self_add a ha
  have eb := sq_self_add b hb
  calc sq c = sq c + (sq a + sq a) + (sq b + sq b) := by rw [ea, eb]; abel
    _ = (sq a + sq b + sq c) + sq a + sq b := by abel
    _ = sq a + sq b := by rw [h0]; abel

theorem chord_vieta (n x1 y1 x2 y2 : K) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
    have : l * x1 + ν = y1 := by simp only [ν]; ring
    rw [this, ← h1]; ring
  have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
  have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
      (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
    intro t; simp only [x3]; ring
  have hA := lin x1
  have hB := lin x2
  rw [e1] at hA; rw [e2] at hB
  simp only [sub_self, mul_zero, zero_mul] at hA hB
  have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
    have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
      linear_combination hB - hA
    rcases mul_eq_zero.mp h' with h | h
    · exact h
    · exact absurd h hd
  have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linear_combination -hA
  have key : ∀ t : K, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t; have := lin t; rw [hc, hc0, zero_mul, zero_add] at this; linear_combination this
  constructor
  · have := key 0; linear_combination this
  · have := key n; linear_combination this

/-- THE GENERAL CHORD LAW of 2-descent on y² = x³ − n²x over any field. -/
theorem descent_chord (n x1 y1 x2 y2 : K) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (a0 : x1 ≠ 0) (b0 : x2 ≠ 0) (an : x1 ≠ n) (bn : x2 ≠ n)
    (c0 : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ 0)
    (cn : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ n) :
    ((sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2),
      sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 - n)) : Q2 K × Q2 K) =
      (sq x1, sq (x1 - n)) + (sq x2, sq (x2 - n)) := by
  obtain ⟨A, B⟩ := chord_vieta n x1 y1 x2 y2 hx h1 h2
  rw [Prod.mk_add_mk]
  exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
    (sq_chord _ _ _ _ (sub_ne_zero.2 an) (sub_ne_zero.2 bn) (sub_ne_zero.2 cn) B)

end GenDescent

#print axioms GenDescent.descent_chord
