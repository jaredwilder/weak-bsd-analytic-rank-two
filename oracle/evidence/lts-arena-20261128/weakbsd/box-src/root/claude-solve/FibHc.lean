import Mathlib

/-!
# THE LAST ARITHMETIC GAP of the E41 close: fib n = hcE n (/solve#2 step 8, Claude Opus 5.5)

fib n  = Σ_{m,k ≥ 0, 2(m²+m+k²+k)+1 = n} (−1)^m (2m+1)     (the f32 theta fiber coefficient, F32Q.fib)
hcE n  = Σ_{a odd, b even, a²+b² = n, a+b ≡ 1 (4)} a        (= a_n(E32) by the CLEAN estate theorem
                                                               E32_LFunction_eq_hc)
Chain (each step numerically checked n ≤ 159):
  4·fib n = Σ_{A,B odd, A²+B² = 2n} χ4(A)·A                    (sign symmetry)
          = Σ_{a²+b² = n, a+b odd} χ4(a+b)·(a+b)               ((A,B) ↦ ((A+B)/2, (A−B)/2))
          = 4·hcE n                                            (swap, b ↦ −b, a ↦ −a)
-/

namespace FibHc
open Finset

def chi4 (x : ℤ) : ℤ := if x % 4 = 1 then 1 else -1

noncomputable def hcE (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

def ex (p : ℕ × ℕ) : ℕ := 2 * (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2) + 1

noncomputable def fibF (n : ℕ) : ℤ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => ex p = n)).sum
    (fun p => (-1 : ℤ) ^ p.1 * (2 * p.1 + 1))

/-- odd pairs on the circle A² + B² = 2n -/
noncomputable def P (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * n : ℤ)) (2 * n) ×ˢ Finset.Icc (-(2 * n : ℤ)) (2 * n)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = 2 * (n : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1)

/-- pairs on a² + b² = n with a + b odd -/
noncomputable def Q (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ (p.1 + p.2) % 2 = 1)

theorem le_sq (a : ℤ) : a ≤ a ^ 2 := by
  rcases le_or_gt a 0 with h | h
  · nlinarith
  · have : 1 ≤ a := by omega
    nlinarith

theorem bound {a N : ℤ} (h : a ^ 2 ≤ N) : -N ≤ a ∧ a ≤ N := by
  have h1 := le_sq a
  have h2 := le_sq (-a)
  constructor <;> nlinarith

theorem chi4_odd_neg (A : ℤ) (hA : A % 2 = 1) : chi4 (-A) * (-A) = chi4 A * A := by
  unfold chi4
  have : A % 4 = 1 ∨ A % 4 = 3 := by omega
  rcases this with h | h
  · have h' : (-A) % 4 = 3 := by omega
    simp [h, h']
  · have h' : (-A) % 4 = 1 := by omega
    simp [h, h']

theorem chi4_nat (m : ℕ) : chi4 (2 * (m : ℤ) + 1) = (-1 : ℤ) ^ m := by
  unfold chi4
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have h : (2 * ((r + r : ℕ) : ℤ) + 1) % 4 = 1 := by push_cast; omega
    rw [if_pos h, show r + r = 2 * r by ring, pow_mul]; simp
  · subst hr
    have h : ¬ (2 * ((2 * r + 1 : ℕ) : ℤ) + 1) % 4 = 1 := by push_cast; omega
    rw [if_neg h, pow_succ, pow_mul]; simp

/-! ### Step 2: the linear bijection P ≅ Q -/

theorem step2 (n : ℕ) :
    (P n).sum (fun p => chi4 p.1 * p.1) = (Q n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
  refine Finset.sum_nbij' (fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) (fun q => (q.1 + q.2, q.1 - q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he, hA, hB⟩ := hp
    set a := (p.1 + p.2) / 2 with ha
    set b := (p.1 - p.2) / 2 with hb
    have hpa : p.1 = a + b := by omega
    have hpb : p.2 = a - b := by omega
    have hab : a ^ 2 + b ^ 2 = (n : ℤ) := by
      rw [hpa, hpb] at he; nlinarith
    have hba := bound (show a ^ 2 ≤ (n : ℤ) by nlinarith [sq_nonneg b])
    have hbb := bound (show b ^ 2 ≤ (n : ℤ) by nlinarith [sq_nonneg a])
    refine ⟨⟨⟨hba.1, hba.2⟩, hbb.1, hbb.2⟩, hab, ?_⟩
    omega
  · intro q hq
    simp only [Finset.mem_coe, P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he, hpar⟩ := hq
    have hs : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = 2 * (n : ℤ) := by nlinarith
    have hb1 := bound (show (q.1 + q.2) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (q.1 - q.2)])
    have hb2 := bound (show (q.1 - q.2) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (q.1 + q.2)])
    refine ⟨⟨⟨hb1.1, hb1.2⟩, hb2.1, hb2.2⟩, hs, hpar, ?_⟩
    omega
  · intro p hp
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨-, -, hA, hB⟩ := hp
    ext <;> simp <;> omega
  · intro q hq
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨-, -, hA, hB⟩ := hp
    have e : (p.1 + p.2) / 2 + (p.1 - p.2) / 2 = p.1 := by omega
    simp only [e]

/-! ### Step 3: Q → 4·hcE -/

noncomputable def Q1 (n : ℕ) : Finset (ℤ × ℤ) := (Q n).filter (fun q => q.1 % 2 = 1)

theorem memQ {n : ℕ} {q : ℤ × ℤ} : q ∈ Q n ↔ ((-(n : ℤ) ≤ q.1 ∧ q.1 ≤ n) ∧ (-(n : ℤ) ≤ q.2 ∧ q.2 ≤ n)) ∧
    q.1 ^ 2 + q.2 ^ 2 = (n : ℤ) ∧ (q.1 + q.2) % 2 = 1 := by
  simp [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem step3a (n : ℕ) :
    (Q n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      2 * (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Q n) (fun q => q.1 % 2 = 1)]
  have hswap : ((Q n).filter (fun q => ¬ q.1 % 2 = 1)).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
    refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.2, hb.1⟩, by linarith, by omega⟩, by omega⟩
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.2, hb.1⟩, by linarith, by omega⟩, by omega⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _
      simp only [add_comm q.1 q.2]
  rw [hswap]
  unfold Q1
  ring

theorem chi4_even_shift (a b : ℤ) (hb : b % 2 = 0) : chi4 (a + -b) = chi4 (a + b) := by
  unfold chi4
  have : (a + -b) % 4 = (a + b) % 4 := by omega
  rw [this]

theorem step3b (n : ℕ) : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) = 0 := by
  have h : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) =
      (Q1 n).sum (fun q => -(chi4 (q.1 + q.2) * q.2)) := by
    refine Finset.sum_nbij' (fun q => (q.1, -q.2)) (fun q => (q.1, -q.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, by omega⟩, hodd⟩
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, by omega⟩, hodd⟩
    · intro q _; simp
    · intro q _; simp
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      have hev : q.2 % 2 = 0 := by omega
      simp only
      rw [chi4_even_shift q.1 q.2 hev]
      ring
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem step3c (n : ℕ) : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.1) = 2 * hcE n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Q1 n) (fun q => (q.1 + q.2) % 4 = 1)]
  have h1 : ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => chi4 (q.1 + q.2) * q.1) =
      ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    simp only [Finset.mem_filter] at hq
    simp [chi4, hq.2]
  have h2 : ((Q1 n).filter (fun q => ¬ (q.1 + q.2) % 4 = 1)).sum (fun q => chi4 (q.1 + q.2) * q.1) =
      ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) := by
    refine Finset.sum_nbij' (fun q => (-q.1, q.2)) (fun q => (-q.1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq ⊢
      obtain ⟨l1, u1, l2, u2, he, hp, hodd, h4⟩ := hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | nlinarith
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq ⊢
      obtain ⟨l1, u1, l2, u2, he, hp, hodd, h4⟩ := hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | nlinarith
    · intro q _; simp
    · intro q _; simp
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq
      obtain ⟨-, -, -, -, -, -, -, h4⟩ := hq
      simp [chi4, h4]
  have h3 : ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) = hcE n := by
    unfold hcE Q1 Q
    rw [Finset.filter_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr (fun q _ => ?_)) (fun _ _ => rfl)
    simp only [and_assoc]
    constructor
    · rintro ⟨he, h1, h2, h3⟩; exact ⟨he, by omega, by omega, by omega⟩
    · rintro ⟨he, h1, h2, h3⟩; exact ⟨he, by omega, by omega, by omega⟩
  rw [h1, h2, h3]
  ring

/-! ### Step 1: P → 4·fibF -/

theorem memP {n : ℕ} {p : ℤ × ℤ} : p ∈ P n ↔ ((-(2 * n : ℤ) ≤ p.1 ∧ p.1 ≤ 2 * n) ∧
    (-(2 * n : ℤ) ≤ p.2 ∧ p.2 ≤ 2 * n)) ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * (n : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1 := by
  simp [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem step1a (n : ℕ) :
    (P n).sum (fun p => chi4 p.1 * p.1) = 2 * ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (P n) (fun p => 0 < p.1)]
  have h : ((P n).filter (fun p => ¬ 0 < p.1)).sum (fun p => chi4 p.1 * p.1) =
      ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) := by
    refine Finset.sum_nbij' (fun p => (-p.1, p.2)) (fun p => (-p.1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨hb, he, hA, hB⟩, hpos⟩ := hp
      refine ⟨⟨⟨⟨by omega, by omega⟩, hb.2⟩, by nlinarith, by omega, hB⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨hb, he, hA, hB⟩, hpos⟩ := hp
      refine ⟨⟨⟨⟨by omega, by omega⟩, hb.2⟩, by nlinarith, by omega, hB⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp
      obtain ⟨⟨_, _, hA, _⟩, _⟩ := hp
      exact (chi4_odd_neg p.1 hA).symm
  rw [h]; ring

theorem step1b (n : ℕ) :
    ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) =
      2 * (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((P n).filter (fun p => 0 < p.1)) (fun p => 0 < p.2)]
  have h : (((P n).filter (fun p => 0 < p.1)).filter (fun p => ¬ 0 < p.2)).sum (fun p => chi4 p.1 * p.1) =
      (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
    refine Finset.sum_nbij' (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨⟨hb, he, hA, hB⟩, hpos⟩, hneg⟩ := hp
      refine ⟨⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, hA, by omega⟩, hpos⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨⟨hb, he, hA, hB⟩, hpos⟩, hneg⟩ := hp
      refine ⟨⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, hA, by omega⟩, hpos⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; rfl
  rw [h]; ring

theorem step1c (n : ℕ) :
    fibF n = (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
  unfold fibF
  refine Finset.sum_nbij' (fun x => (2 * (x.1 : ℤ) + 1, 2 * (x.2 : ℤ) + 1))
    (fun p => (((p.1 - 1) / 2).toNat, ((p.2 - 1) / 2).toNat)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, memP,
      and_assoc] at hx ⊢
    obtain ⟨_, _, hex⟩ := hx
    have hz : ((ex x : ℕ) : ℤ) = (n : ℤ) := by rw [hex]
    simp only [ex] at hz
    push_cast at hz
    have hs : (2 * (x.1 : ℤ) + 1) ^ 2 + (2 * (x.2 : ℤ) + 1) ^ 2 = 2 * (n : ℤ) := by nlinarith
    have b1 := bound (show (2 * (x.1 : ℤ) + 1) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (2 * (x.2 : ℤ) + 1)])
    have b2 := bound (show (2 * (x.2 : ℤ) + 1) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (2 * (x.1 : ℤ) + 1)])
    refine ⟨b1.1, b1.2, b2.1, b2.2, hs, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, memP,
      and_assoc] at hp ⊢
    obtain ⟨l1, u1, l2, u2, he, hA, hB, hp1, hp2⟩ := hp
    have hm : (((p.1 - 1) / 2).toNat : ℤ) = (p.1 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have hk : (((p.2 - 1) / 2).toNat : ℤ) = (p.2 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have e1 : p.1 = 2 * (((p.1 - 1) / 2).toNat : ℤ) + 1 := by rw [hm]; omega
    have e2 : p.2 = 2 * (((p.2 - 1) / 2).toNat : ℤ) + 1 := by rw [hk]; omega
    set m := ((p.1 - 1) / 2).toNat
    set k := ((p.2 - 1) / 2).toNat
    have hexz : ((ex (m, k) : ℕ) : ℤ) = (n : ℤ) := by
      simp only [ex]; push_cast
      rw [e1, e2] at he; nlinarith
    have hex : ex (m, k) = n := by exact_mod_cast hexz
    have hmn : m ≤ ex (m, k) := by simp only [ex]; nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (k ^ 2)]
    have hkn : k ≤ ex (m, k) := by simp only [ex]; nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (k ^ 2)]
    refine ⟨by omega, by omega, hex⟩
  · intro x _
    have h1 : (2 * (x.1 : ℤ) + 1 - 1) / 2 = x.1 := by omega
    have h2 : (2 * (x.2 : ℤ) + 1 - 1) / 2 = x.2 := by omega
    simp only [h1, h2, Int.toNat_natCast]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp
    obtain ⟨⟨⟨_, _, hA, hB⟩, hp1⟩, hp2⟩ := hp
    have hm : (((p.1 - 1) / 2).toNat : ℤ) = (p.1 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have hk : (((p.2 - 1) / 2).toNat : ℤ) = (p.2 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    ext
    · simp only; rw [hm]; omega
    · simp only; rw [hk]; omega
  · intro x _
    simp only
    rw [chi4_nat]

/-- **THE LAST ARITHMETIC GAP, CLOSED**: fibF n = hcE n for every n. -/
theorem fib_eq_hc (n : ℕ) : fibF n = hcE n := by
  have e1 := step1a n
  have e2 := step1b n
  have e3 := step1c n
  have e4 := step2 n
  have e5 := step3a n
  have e6 := step3b n
  have e7 := step3c n
  have split : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.1) + (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  linarith

end FibHc

#print axioms FibHc.step2
#print axioms FibHc.fib_eq_hc
