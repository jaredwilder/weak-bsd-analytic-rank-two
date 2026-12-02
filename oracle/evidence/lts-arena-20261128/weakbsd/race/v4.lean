import FormalConjectures.Millennium.BSD
/-! /solve#2 step 18 (/thinkbigger): the NORMALIZATION ENGINE for the Hecke character of y² = x³ - x.
For a + bi with odd norm (a + b odd), EXACTLY ONE of its four unit rotations
a+bi, i(a+bi) = -b+ai, -(a+bi), -i(a+bi) = b-ai is normalized (≡ 1 mod 2+2i: x odd, y even, x+y ≡ 1 mod 4). -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1

instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

theorem exists_normalized_rotation (a b : ℤ) (h : (a + b) % 2 = 1) :
    Normd a b ∨ Normd (-b) a ∨ Normd (-a) (-b) ∨ Normd b (-a) := by
  unfold Normd; omega

theorem normalized_rotation_unique (a b : ℤ) :
    ¬ (Normd a b ∧ Normd (-b) a) ∧ ¬ (Normd a b ∧ Normd (-a) (-b)) ∧ ¬ (Normd a b ∧ Normd b (-a)) ∧
    ¬ (Normd (-b) a ∧ Normd (-a) (-b)) ∧ ¬ (Normd (-b) a ∧ Normd b (-a)) ∧
    ¬ (Normd (-a) (-b) ∧ Normd b (-a)) := by
  unfold Normd; omega

/-- closure: the product of two normalized Gaussian integers is normalized
((a+bi)(c+di) = (ac - bd) + (ad + bc) i). -/
def NormdZ (x y : ZMod 4) : Prop := (x = 1 ∧ y = 0) ∨ (x = 3 ∧ y = 2)

instance (x y : ZMod 4) : Decidable (NormdZ x y) := by unfold NormdZ; infer_instance

lemma cast4 (x : ℤ) : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) := by
  have h := ZMod.intCast_mod x 4
  push_cast at h
  exact h.symm

lemma normd_iff (x y : ℤ) : Normd x y ↔ NormdZ (x : ZMod 4) (y : ZMod 4) := by
  have e1 : Normd x y ↔ (x % 4 = 1 ∧ y % 4 = 0) ∨ (x % 4 = 3 ∧ y % 4 = 2) := by unfold Normd; omega
  rw [e1, cast4 x, cast4 y]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide

lemma normdZ_mul : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ c d → NormdZ (a * c - b * d) (a * d + b * c) := by
  decide

theorem normalized_mul {a b c d : ℤ} (h1 : Normd a b) (h2 : Normd c d) : Normd (a * c - b * d) (a * d + b * c) := by
  rw [normd_iff] at *
  push_cast
  exact normdZ_mul _ _ _ _ h1 h2

/-! /solve#2 step 19 (/kbk rapid r1): the normalization engine on Mathlib's GaussianInt (ℤ[i] = Zsqrtd (-1)). -/
#check @GaussianInt
#check @Zsqrtd.norm_mul
#check @Zsqrtd.norm_def
#check @GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime
#check (inferInstance : EuclideanDomain GaussianInt)
#check (inferInstance : UniqueFactorizationMonoid GaussianInt)

/-- normalized Gaussian integer: ≡ 1 mod (2 + 2i) -/
def NormdG (z : GaussianInt) : Prop := Normd z.re z.im

theorem normdG_mul {z w : GaussianInt} (hz : NormdG z) (hw : NormdG w) : NormdG (z * w) := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have := normalized_mul hz hw
  convert this using 2 <;> ring

theorem normG_mul (z w : GaussianInt) : Zsqrtd.norm (z * w) = Zsqrtd.norm z * Zsqrtd.norm w := Zsqrtd.norm_mul z w

/-- the Hecke character value of a normalized element is the element itself; its real part is the coefficient's
contribution, and the character is multiplicative on normalized elements (closure + norm multiplicativity). -/
theorem normdG_one : NormdG 1 := by unfold NormdG Normd; decide
