import Mathlib

open scoped WeierstrassCurve.Projective Classical

namespace Q4aProof

/-! ### Section 1: Elementary Weierstrass algebra (characteristic-free) -/

section Alg
variable {R : Type*} [CommRing R]

/-- Explicit homogeneous Weierstrass polynomial `Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)`. -/
def wPoly (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : R :=
  p 1 ^ 2 * p 2 + W.a₁ * p 0 * p 1 * p 2 + W.a₃ * p 1 * p 2 ^ 2 -
    (p 0 ^ 3 + W.a₂ * p 0 ^ 2 * p 2 + W.a₄ * p 0 * p 2 ^ 2 + W.a₆ * p 2 ^ 3)

/-- Explicit partial derivatives `(∂_X, ∂_Y, ∂_Z)` of `wPoly`. -/
def wGrad (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : Fin 3 → R :=
  ![W.a₁ * p 1 * p 2 - (3 * p 0 ^ 2 + 2 * W.a₂ * p 0 * p 2 + W.a₄ * p 2 ^ 2),
    2 * p 1 * p 2 + W.a₁ * p 0 * p 2 + W.a₃ * p 2 ^ 2,
    p 1 ^ 2 + W.a₁ * p 0 * p 1 + 2 * W.a₃ * p 1 * p 2 -
      (W.a₂ * p 0 ^ 2 + 2 * W.a₄ * p 0 * p 2 + 3 * W.a₆ * p 2 ^ 2)]

def dot3 (u v : Fin 3 → R) : R := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross3 (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : Fin 3 → R :=
  ![p 0, -p 1 - W.a₁ * p 0 - W.a₃ * p 2, p 2]

/-- Shift `X' = X - r Z`, `Y' = Y - t Z`, `Z' = Z`. -/
def shiftW (W : WeierstrassCurve.Projective R) (r t : R) : WeierstrassCurve.Projective R where
  a₁ := W.a₁
  a₂ := W.a₂ + 3 * r
  a₃ := W.a₃ + W.a₁ * r + 2 * t
  a₄ := W.a₄ - W.a₁ * t + 2 * W.a₂ * r + 3 * r ^ 2
  a₆ := W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - W.a₃ * t - W.a₁ * r * t - t ^ 2

def shiftVec (r t : R) (p : Fin 3 → R) : Fin 3 → R :=
  ![p 0 - r * p 2, p 1 - t * p 2, p 2]

lemma wPoly_map {S : Type*} [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    wPoly (W.map f) (fun i => f (p i)) = f (wPoly W p) := by
  simp [wPoly]

lemma wGrad_map {S : Type*} [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) (i : Fin 3) :
    wGrad (W.map f) (fun j => f (p j)) i = f (wGrad W p i) := by
  fin_cases i <;> simp [wGrad]

lemma wPoly_smul (W : WeierstrassCurve.Projective R) (c : R) (p : Fin 3 → R) :
    wPoly W (fun i => c * p i) = c ^ 3 * wPoly W p := by
  simp [wPoly]; ring

lemma wPoly_negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    wPoly W (negVec W p) = wPoly W p := by
  simp [wPoly, negVec]; ring

lemma negVec_negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    negVec W (negVec W p) = p := by
  ext i; fin_cases i <;> simp [negVec] <;> ring

lemma wPoly_shiftVec (W : WeierstrassCurve.Projective R) (r t : R) (p : Fin 3 → R) :
    wPoly (shiftW W r t) (shiftVec r t p) = wPoly W p := by
  simp [wPoly, shiftW, shiftVec]; ring

lemma shiftVec_inv (r t : R) (p : Fin 3 → R) :
    shiftVec (-r) (-t) (shiftVec r t p) = p := by
  ext i; fin_cases i <;> simp [shiftVec] <;> ring

lemma wGrad_shiftVec_dot (W : WeierstrassCurve.Projective R) (r t : R) (p v : Fin 3 → R) :
    dot3 (wGrad (shiftW W r t) (shiftVec r t p)) (shiftVec r t v) = dot3 (wGrad W p) v := by
  simp [dot3, wGrad, shiftW, shiftVec]; ring

lemma wGrad_negVec_ne_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    (p : Fin 3 → k) (h : wGrad W p ≠ 0) : wGrad W (negVec W p) ≠ 0 := by
  intro h0
  apply h
  have h0' : ∀ i : Fin 3, wGrad W (negVec W p) i = 0 := fun i => congrFun h0 i
  have e0 := h0' 0; have e1 := h0' 1; have e2 := h0' 2
  simp [wGrad, negVec] at e0 e1 e2
  ext i; fin_cases i <;> simp [wGrad]
  · linear_combination e0 + W.a₁ * e1
  · linear_combination -e1
  · linear_combination e2 + W.a₃ * e1

lemma wGrad_shiftVec_ne_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    (r t : k) (p : Fin 3 → k) (h : wGrad W p ≠ 0) :
    wGrad (shiftW W r t) (shiftVec r t p) ≠ 0 := by
  intro h0
  apply h
  ext i
  have : dot3 (wGrad W p) (Pi.single i 1) = 0 := by
    rw [← wGrad_shiftVec_dot W r t p (Pi.single i 1), h0]
    simp [dot3]
  fin_cases i <;> simpa [dot3] using this

lemma euler_wPoly (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    dot3 (wGrad W p) p = 3 * wPoly W p := by
  simp [dot3, wGrad, wPoly]; ring

lemma taylor_wPoly (W : WeierstrassCurve.Projective R) (u d : R) (p v : Fin 3 → R) :
    ∃ Q : R, wPoly W (fun i => u * p i + d * v i) =
      u ^ 3 * wPoly W p + u ^ 2 * d * dot3 (wGrad W p) v + d ^ 2 * Q := by
  refine ⟨u * (v 1 ^ 2 * p 2 + 2 * p 1 * v 1 * v 2 + W.a₁ * (v 0 * v 1 * p 2 + v 0 * p 1 * v 2 + p 0 * v 1 * v 2) +
    W.a₃ * (2 * v 1 * p 2 * v 2 + p 1 * v 2 ^ 2) -
    (3 * p 0 * v 0 ^ 2 + W.a₂ * (v 0 ^ 2 * p 2 + 2 * p 0 * v 0 * v 2) +
     W.a₄ * (2 * v 0 * p 2 * v 2 + p 0 * v 2 ^ 2) + 3 * W.a₆ * p 2 * v 2 ^ 2)) +
    d * wPoly W v, ?_⟩
  simp [wPoly, dot3, wGrad]; ring

lemma dot3_cross3_left (u v : Fin 3 → R) : dot3 (cross3 u v) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Fin 3 → R) : dot3 (cross3 u v) v = 0 := by
  simp [dot3, cross3]; ring

/-- Two vectors orthogonal to two linearly independent vectors in `k³` are proportional. -/
-- (v2: dead lemma eq_smul_of_dot3_eq_zero removed - 9 kernel errors, no caller; the _ne variant is self-contained)

lemma eq_smul_of_dot3_eq_zero_ne {k : Type*} [Field k] {p v ℓ n : Fin 3 → k}
    (hind : cross3 p v ≠ 0)
    (hℓp : dot3 ℓ p = 0) (hℓv : dot3 ℓ v = 0) (hℓ : ℓ ≠ 0)
    (hnp : dot3 n p = 0) (hnv : dot3 n v = 0) (hn : n ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, ℓ i = c * n i := by
  have elim : ∀ w : Fin 3 → k, dot3 w p = 0 → dot3 w v = 0 →
      ∀ i j : Fin 3, w i * cross3 p v j = w j * cross3 p v i := by
    intro w hwp hwv i j
    simp only [dot3] at hwp hwv
    fin_cases i <;> fin_cases j <;>
      first
        | simp only [cross3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
        | simp only [cross3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        | skip
    all_goals first
      | ring1
      | linear_combination (v 2) * hwp - (p 2) * hwv
      | linear_combination (p 2) * hwv - (v 2) * hwp
      | linear_combination (v 1) * hwp - (p 1) * hwv
      | linear_combination (p 1) * hwv - (v 1) * hwp
      | linear_combination (v 0) * hwp - (p 0) * hwv
      | linear_combination (p 0) * hwv - (v 0) * hwp
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, cross3 p v i₀ ≠ 0 := by
    by_contra h; push_neg at h; exact hind (funext h)
  have hℓe := fun j => elim ℓ hℓp hℓv j i₀
  have hne := fun j => elim n hnp hnv j i₀
  have hℓi₀ : ℓ i₀ ≠ 0 := by
    intro hz; apply hℓ; ext j
    exact (mul_eq_zero.mp (by rw [hℓe j, hz, zero_mul])).resolve_right hi₀
  have hni₀ : n i₀ ≠ 0 := by
    intro hz; apply hn; ext j
    exact (mul_eq_zero.mp (by rw [hne j, hz, zero_mul])).resolve_right hi₀
  refine ⟨ℓ i₀ / n i₀, div_ne_zero hℓi₀ hni₀, fun j => ?_⟩
  have h1 := hℓe j; have h2 := hne j
  -- (v2) cancel cross3 p v i₀ on the cross-multiplied identity, then divide (v1's field_simp lost the goal)
  have key : ℓ j * n i₀ = ℓ i₀ * n j := by
    apply mul_right_cancel₀ hi₀
    linear_combination n i₀ * h1 - ℓ i₀ * h2
  rw [div_mul_eq_mul_div, eq_div_iff hni₀]
  exact key

/-- Key characteristic-free Bézout lemma: on a Weierstrass cubic over ANY field `k`,
    no nonzero line can pass through a singular point `s` AND either (a) two distinct
    nonsingular points `p, q`, or (b) be tangent at a nonsingular point `p`. -/
lemma nonsingular_of_line_on_cubic {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    {ℓ p q r : Fin 3 → k} (hℓ : ℓ ≠ 0)
    (hpW : wPoly W p = 0) (hpG : wGrad W p ≠ 0)
    (hqW : wPoly W q = 0) (hqG : wGrad W q ≠ 0)
    (hrW : wPoly W r = 0) (hr0 : r ≠ 0)
    (hℓp : dot3 ℓ p = 0) (hℓq : dot3 ℓ q = 0) (hℓr : dot3 ℓ r = 0)
    (hcase : cross3 p q ≠ 0 ∨ ∃ c : k, c ≠ 0 ∧ ∀ i, ℓ i = c * wGrad W p i) :
    wGrad W r ≠ 0 := by
  intro hrG
  -- `r 2 ≠ 0`, because at `Z = 0` the curve equation gives `X = 0` and `wGrad_Z(0, Y, 0) = Y² ≠ 0`.
  have hr2 : r 2 ≠ 0 := by
    intro hz
    have hx : r 0 = 0 := by
      have : -(r 0 ^ 3) = 0 := by simpa [wPoly, hz] using hrW
      exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (neg_eq_zero.mp this)
    have hy : r 1 ≠ 0 := by
      intro hy0; apply hr0; ext i; fin_cases i <;> assumption
    have hgz : wGrad W r 2 = 0 := congrFun hrG 2
    simp [wGrad, hx, hz] at hgz
    exact hy hgz
  -- Translate `r` to `(0, 0, 1)` via `shiftW` so `a₃' = a₄' = a₆' = 0`.
  let a := r 0 / r 2; let b := r 1 / r 2
  let W' := shiftW W a b
  let p' := shiftVec a b p; let q' := shiftVec a b q; let r' := shiftVec a b r
  let ℓ' : Fin 3 → k := ![ℓ 0, ℓ 1, ℓ 0 * a + ℓ 1 * b + ℓ 2]
  have hℓ' : ℓ' ≠ 0 := by
    intro h0; apply hℓ; ext i
    have e0 : ℓ 0 = 0 := congrFun h0 0
    have e1 : ℓ 1 = 0 := congrFun h0 1
    have e2 : ℓ 0 * a + ℓ 1 * b + ℓ 2 = 0 := congrFun h0 2
    fin_cases i <;> simp [e0, e1] at e2 ⊢ <;> exact e2
  have hdot_shift : ∀ v : Fin 3 → k, dot3 ℓ' (shiftVec a b v) = dot3 ℓ v := by
    intro v; simp [dot3, ℓ', shiftVec]; ring
  have hr'_eq : ∀ i : Fin 3, r' i = r 2 * (![0, 0, 1] : Fin 3 → k) i := by
    intro i; fin_cases i <;> simp [r', shiftVec, a, b] <;> field_simp [hr2] <;> ring
  have hW'_r : wPoly W' ![0, 0, 1] = 0 := by
    have : r 2 ^ 3 * wPoly W' ![0, 0, 1] = 0 := by
      rw [← wPoly_smul, show (fun i => r 2 * ![0, 0, 1] i) = r' from (funext hr'_eq).symm,
          wPoly_shiftVec, hrW]
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hr2)
  have hG'_r : wGrad W' ![0, 0, 1] = 0 := by
    have h0 : wGrad W' r' = 0 := by
      by_contra hne
      apply wGrad_shiftVec_ne_zero W (-a) (-b) r' hne
      simp [shiftVec_inv, W', r']
      -- Simpler: use dot product invariance directly
    have h0' : wGrad W' r' = 0 := by
      ext i
      have hd : dot3 (wGrad W' r') (shiftVec a b (shiftVec (-a) (-b) (Pi.single i 1))) = 0 := by
        rw [wGrad_shiftVec_dot, hrG]; simp [dot3]
      rw [shiftVec_inv] at hd
      fin_cases i <;> simpa [dot3] using hd
    ext i
    have hi := congrFun h0' i
    have hsc : wGrad W' r' i = r 2 ^ 2 * wGrad W' ![0, 0, 1] i := by
      rw [show r' = fun j => r 2 * ![0, 0, 1] j from funext hr'_eq]
      fin_cases i <;> simp [wGrad] <;> ring
    rw [hsc] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 hr2)
  have ha6 : W'.a₆ = 0 := by
    have := hW'_r; simp [wPoly] at this; exact this
  have ha4 : W'.a₄ = 0 := by
    have := congrFun hG'_r 0; simp [wGrad] at this; exact this
  have ha3 : W'.a₃ = 0 := by
    have := congrFun hG'_r 1; simp [wGrad] at this; exact this
  have hℓ'2 : ℓ' 2 = 0 := by
    have := hdot_shift r; rw [hℓr] at this
    rw [show shiftVec a b r = fun i => r 2 * ![0, 0, 1] i from funext hr'_eq] at this
    simp [dot3] at this
    exact (mul_eq_zero.mp this).resolve_left hr2
  have hp'W : wPoly W' p' = 0 := by rw [wPoly_shiftVec, hpW]
  have hq'W : wPoly W' q' = 0 := by rw [wPoly_shiftVec, hqW]
  have hp'G : wGrad W' p' ≠ 0 := wGrad_shiftVec_ne_zero W a b p hpG
  have hq'G : wGrad W' q' ≠ 0 := wGrad_shiftVec_ne_zero W a b q hqG
  have hℓ'p : dot3 ℓ' p' = 0 := by rw [hdot_shift, hℓp]
  have hℓ'q : dot3 ℓ' q' = 0 := by rw [hdot_shift, hℓq]
  -- Now `ℓ' = ![ℓ' 0, ℓ' 1, 0] ≠ 0`, and `a₃ = a₄ = a₆ = 0`.
  have hcubic : ∀ v : Fin 3 → k, wPoly W' v = 0 → dot3 ℓ' v = 0 →
      (v 0 = 0 ∧ v 1 = 0) ∨
      (ℓ' 1 ≠ 0 ∧ v 0 ≠ 0 ∧
        let lam := -(ℓ' 0 / ℓ' 1)
        v 1 = lam * v 0 ∧ v 0 = (lam ^ 2 + W'.a₁ * lam - W'.a₂) * v 2) ∨
      (ℓ' 1 = 0 ∧ v 0 = 0 ∧ v 2 = 0) := by
    intro v hvW hvℓ
    by_cases h1 : ℓ' 1 = 0
    · have h0 : ℓ' 0 ≠ 0 := by
        intro h00; apply hℓ'; ext i; fin_cases i <;> assumption
      have hv0 : v 0 = 0 := by
        simp [dot3, h1, hℓ'2] at hvℓ; exact (mul_eq_zero.mp hvℓ).resolve_left h0
      have hvW' : v 1 ^ 2 * v 2 = 0 := by
        simpa [wPoly, hv0, ha3, ha4, ha6] using hvW
      rcases mul_eq_zero.mp hvW' with hy2 | hz
      · left; exact ⟨hv0, pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hy2⟩
      · right; right; exact ⟨h1, hv0, hz⟩
    · let lam := -(ℓ' 0 / ℓ' 1)
      have hv1 : v 1 = lam * v 0 := by
        simp [dot3, hℓ'2] at hvℓ
        field_simp [h1]; linear_combination hvℓ
      by_cases hv0 : v 0 = 0
      · left; exact ⟨hv0, by simp [hv1, hv0]⟩
      · right; left; refine ⟨h1, hv0, hv1, ?_⟩
        have hfac : v 0 ^ 2 * ((lam ^ 2 + W'.a₁ * lam - W'.a₂) * v 2 - v 0) = 0 := by
          have := hvW; simp only [wPoly, hv1, ha3, ha4, ha6] at this; linear_combination this
        have := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hv0)
        linear_combination -this
  have hnot_sing : ∀ v : Fin 3 → k, wGrad W' v ≠ 0 → ¬(v 0 = 0 ∧ v 1 = 0) := by
    intro v hv ⟨h0, h1⟩; apply hv; ext i
    fin_cases i <;> simp [wGrad, h0, h1, ha3, ha4, ha6]
  have hp_c := (hcubic p' hp'W hℓ'p).resolve_left (hnot_sing p' hp'G)
  have hq_c := (hcubic q' hq'W hℓ'q).resolve_left (hnot_sing q' hq'G)
  rcases hcase with hcross | ⟨c, hc, hℓG⟩
  · -- Case (a): `p, q` linearly independent ⇒ `p', q'` linearly independent, contradiction!
    have hcross' : cross3 p' q' ≠ 0 := by
      intro h0; apply hcross
      have hlin : ∀ i, cross3 p q i = 0 := by
        have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
        simp [cross3, p', q', shiftVec] at e0 e1 e2
        intro i; fin_cases i <;> simp [cross3]
        · linear_combination e0 + a * e2 - b * e1
        · linear_combination e1
        · linear_combination e2
      exact funext hlin
    apply hcross'
    rcases hp_c with ⟨h1, hp0, hp1, hpx⟩ | ⟨h1, hp0, hp2⟩ <;>
    rcases hq_c with ⟨_, hq0, hq1, hqx⟩ | ⟨h1', hq0, hq2⟩
    · have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      have hq2 : q' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hqx; exact hq0 hqx
      ext i; fin_cases i <;> simp [cross3, hp1, hq1, hpx, hqx] <;> ring
    · exact (h1' h1).elim
    · exact (h1 ‹_›).elim
    · ext i; fin_cases i <;> simp [cross3, hp0, hq0, hp2, hq2]
  · -- Case (b): `ℓ = c • wGrad W p` ⇒ `dot3 (wGrad W' p') ![0, 0, 1] = 0`, contradicting `x³ ≠ 0`!
    have hgz0 : wGrad W' p' 2 = 0 := by
      have h1 : dot3 ℓ' ![0, 0, 1] = 0 := by simp [dot3, hℓ'2]
      have h2 : dot3 ℓ' ![0, 0, 1] = dot3 ℓ (shiftVec (-a) (-b) ![0, 0, 1]) := by
        have := hdot_shift (shiftVec (-a) (-b) ![0, 0, 1]); rwa [shiftVec_inv] at this
      rw [h2] at h1
      have h3 : dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
        have : c * dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
          simpa [dot3, Finset.sum_mul, mul_assoc, hℓG] using by
            rw [← h1]; simp [dot3, hℓG]; ring
        exact (mul_eq_zero.mp this).resolve_left hc
      rw [← wGrad_shiftVec_dot W a b p (shiftVec (-a) (-b) ![0, 0, 1]), shiftVec_inv] at h3
      simpa [dot3] using h3
    rcases hp_c with ⟨_, hp0, hp1, hpx⟩ | ⟨_, hp0, hp2⟩
    · have : wGrad W' p' 2 = p' 0 ^ 3 / p' 2 := by
        have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
        simp [wGrad, hp1, ha3, ha4, ha6]; field_simp [hp2]
        linear_combination p' 0 ^ 2 * hpx
      have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      rw [this] at hgz0
      exact div_ne_zero (pow_ne_zero 3 hp0) hp2 hgz0
    · simp [wGrad, hp0, hp2, ha3, ha4, ha6] at hgz0
      have hp1 : p' 1 ≠ 0 := by
        intro h1; apply hp'G; ext i; fin_cases i <;> simp [wGrad, hp0, h1, hp2, ha3, ha4, ha6]
      exact hp1 hgz0

end Alg

/-! ### Section 2: DVR topology helpers (using only compactness + finite residue field) -/

section DVR
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- Principal ideal `π^m R` as a set. -/
def piPow (π : R) (m : ℕ) : Set R := Set.range fun y : R => π ^ m * y

lemma piPow_mem_iff {π : R} (m : ℕ) (x : R) :
    x ∈ piPow π m ↔ x ∈ Ideal.span ({π ^ m} : Set R) := by
  simp only [piPow, Set.mem_range, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, eq_comm]

lemma isClosed_piPow (π : R) (m : ℕ) : IsClosed (piPow π m) :=
  (isCompact_range (continuous_const.mul continuous_id)).isClosed

lemma exists_finset_coset_reps {π : R} (hπ : Irreducible π) :
    ∀ m : ℕ, ∃ F : Finset R, ∀ x : R, ∃ r ∈ F, x - r ∈ piPow π m := by
  intro m
  induction m with
  | zero =>
    exact ⟨{0}, fun x => ⟨0, Finset.mem_singleton_self 0, ⟨x, by simp⟩⟩⟩
  | succ m ih =>
    obtain ⟨F, hF⟩ := ih
    letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    let R0 : Finset R := Finset.univ.image (Function.surjInv IsLocalRing.residue_surjective)
    have hR0 : ∀ y : R, ∃ s ∈ R0, y - s ∈ piPow π 1 := by
      intro y
      let s := Function.surjInv IsLocalRing.residue_surjective (IsLocalRing.residue R y)
      refine ⟨s, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
      exact (IsLocalRing.residue_eq_zero_iff (y - s)).mp (by
        simp [map_sub, s, Function.surjInv_eq IsLocalRing.residue_surjective])
    refine ⟨F.biUnion fun r => R0.image fun s => r + π ^ m * s, fun x => ?_⟩
    obtain ⟨r, hr, y, hy⟩ := hF x
    obtain ⟨s, hs, z, hz⟩ := hR0 y
    refine ⟨r + π ^ m * s,
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ hs⟩, ⟨z, ?_⟩⟩
    calc x - (r + π ^ m * s) = (x - r) - π ^ m * s := by ring
      _ = π ^ m * (y - s) := by rw [hy]; ring
      _ = π ^ m * (π ^ 1 * z) := by rw [hz]
      _ = π ^ (m + 1) * z := by rw [pow_succ]; ring

lemma isOpen_coset_piPow (π : R) (m : ℕ) (a : R) (hO : IsOpen (piPow π m)) :
    IsOpen ((a + ·) '' piPow π m) := by
  have : (a + ·) '' piPow π m = (fun x => x - a) ⁻¹' piPow π m := by
    ext x; simp [Set.mem_image, piPow]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
    · rintro ⟨y, hy⟩; exact ⟨π ^ m * y, ⟨y, rfl⟩, by linear_combination hy⟩
  rw [this]
  exact hO.preimage (continuous_id.sub continuous_const)

lemma isOpen_piPow {π : R} (hπ : Irreducible π) (m : ℕ) : IsOpen (piPow π m) := by
  obtain ⟨F, hF⟩ := exists_finset_coset_reps hπ m
  have hcompl : (piPow π m)ᶜ =
      ⋃ r ∈ F.filter (fun r => r ∉ piPow π m), (fun y : R => r + π ^ m * y) '' Set.univ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Set.mem_image,
      Set.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨r, hr, y, hy⟩ := hF x
      refine ⟨r, ⟨hr, ?_⟩, y, by linear_combination -hy⟩
      intro hrp; apply hx
      obtain ⟨w, hw⟩ := hrp
      exact ⟨w + y, by linear_combination -hy + hw⟩
    · rintro ⟨r, ⟨_, hrp⟩, y, rfl⟩ hx
      apply hrp
      obtain ⟨w, hw⟩ := hx
      exact ⟨w - y, by linear_combination hw⟩
  rw [← isClosed_compl_iff, hcompl]
  exact Finset.isClosed_biUnion _ fun r _ =>
    (isCompact_univ.image (continuous_const.add (continuous_const.mul continuous_id))).isClosed

lemma isUnit_iff_not_mem_piPow_one {π : R} (hπ : Irreducible π) (x : R) :
    IsUnit x ↔ x ∉ piPow π 1 := by
  rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
  exact IsLocalRing.notMem_maximalIdeal.symm

lemma isClosed_isUnit {π : R} (hπ : Irreducible π) : IsClosed {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isOpen_piPow hπ 1).isClosed_compl

lemma isOpen_isUnit {π : R} (hπ : Irreducible π) : IsOpen {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isClosed_piPow π 1).isOpen_compl

lemma continuous_residue {π : R} (hπ : Irreducible π) :
    @Continuous R (IsLocalRing.ResidueField R) _ ⊥ (IsLocalRing.residue R) := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  rw [continuous_bot]
  intro c
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
  have : IsLocalRing.residue R ⁻¹' {IsLocalRing.residue R r} =
      (r + ·) '' piPow π 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, piPow]
    rw [show IsLocalRing.residue R x = IsLocalRing.residue R r ↔
        IsLocalRing.residue R (x - r) = 0 by simp [map_sub, sub_eq_zero]]
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton,
        dvd_iff_exists_eq_mul_right]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨π * y, ⟨y, by ring⟩, by linear_combination -hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
  rw [this]
  exact isOpen_coset_piPow π 1 r (isOpen_piPow hπ 1)

/-- Dividing a continuous map `f : X → R` taking values in `π^m R` by `π^m` is continuous. -/
lemma continuous_div_piPow {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (m : ℕ) {f g : X → R} (hf : Continuous f) (hfg : ∀ x, f x = π ^ m * g x) :
    Continuous g := by
  let φ : R → piPow π m := fun y => ⟨π ^ m * y, ⟨y, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩
  have hcont : Continuous φ := (continuous_const.mul continuous_id).subtype_mk _
  let e : R ≃ₜ piPow π m :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hcont)
  have hg : g = e.symm ∘ fun x => ⟨f x, ⟨g x, (hfg x).symm⟩⟩ := by
    ext x
    exact hbij.1 (show φ (g x) = φ (e.symm ⟨f x, ⟨g x, (hfg x).symm⟩⟩) by
      rw [show φ (e.symm _) = e (e.symm _) from rfl, e.apply_symm_apply]
      exact Subtype.ext (hfg x).symm)
  rw [hg]
  exact e.symm.continuous.comp (hf.subtype_mk _)

/-- Local primitive rescaling lemma: near `x₀` where `F x₀ ≠ 0`, `F x = π^m • g x`
    with `g` continuous and primitive (some coordinate a unit). -/
lemma exists_open_nhd_primitive {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (F : X → Fin 3 → R) (hF : Continuous F) (x₀ : X) (hne : F x₀ ≠ 0) :
    ∃ (U : Set X) (hU : IsOpen U) (_ : x₀ ∈ U) (m : ℕ) (g : X → Fin 3 → R),
      ContinuousOn g U ∧
      (∀ x ∈ U, ∀ i, F x i = π ^ m * g x i) ∧
      (∀ x ∈ U, ∃ i, IsUnit (g x i)) := by
  have hval : ∀ i, F x₀ i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), F x₀ i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  have hex : ∃ i, F x₀ i ≠ 0 := by by_contra h; push_neg at h; exact hne (funext h)
  let I : Finset (Fin 3) := Finset.univ.filter fun i => F x₀ i ≠ 0
  have hI : I.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : F x₀ i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv0 : ∀ i, F x₀ i ∈ piPow π m := by
    intro i
    by_cases hi : F x₀ i = 0
    · exact ⟨0, by simp [hi]⟩
    · have hle : m ≤ deg i := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      refine ⟨(u : R) * π ^ (deg i - m), ?_⟩
      rw [hu, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hle]
  have hndiv0 : F x₀ i₀ ∉ piPow π (m + 1) := by
    have hi₀ : F x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    rintro ⟨y, hy⟩
    have : (u : R) = π * y := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      rw [show π ^ m * (u : R) = F x₀ i₀ by rw [hu, mul_comm], hy, pow_succ, mul_assoc]
    exact (isUnit_iff_not_mem_piPow_one hπ (u : R)).mp u.isUnit ⟨y, this⟩
  let U : Set X := ⋂ i : Fin 3, (fun x => F x i) ⁻¹' ((F x₀ i + ·) '' piPow π (m + 1))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_coset_piPow π (m + 1) (F x₀ i) (isOpen_piPow hπ (m + 1))).preimage
      ((continuous_apply i).comp hF)
  have hx₀U : x₀ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact ⟨0, ⟨0, by simp⟩, by simp⟩
  have hmemU : ∀ x ∈ U, ∀ i, F x i ∈ piPow π m := by
    intro x hx i
    have hxi : F x i - F x₀ i ∈ piPow π (m + 1) := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i
      exact ⟨π * y, by linear_combination -hy⟩
    obtain ⟨a, ha⟩ := hdiv0 i
    obtain ⟨b, hb⟩ := hxi
    exact ⟨a + π * b, by rw [pow_succ] at hb; linear_combination ha + hb⟩
  -- Choose `g` via divisibility on `U` (and `0` outside `U`).
  let g : X → Fin 3 → R := fun x i =>
    if hx : x ∈ U then (hmemU x hx i).choose else 0
  have hfg : ∀ x ∈ U, ∀ i, F x i = π ^ m * g x i := fun x hx i => by
    simp only [g, dif_pos hx]
    exact (hmemU x hx i).choose_spec.symm
  have hgU : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_pi fun i => ?_
    exact continuous_div_piPow hπ m
      (((continuous_apply i).comp hF).comp continuous_subtype_val)
      (fun x => hfg x.1 x.2 i)
  have hprim : ∀ x ∈ U, ∃ i, IsUnit (g x i) := fun x hx => by
    refine ⟨i₀, (isUnit_iff_not_mem_piPow_one hπ _).mpr ?_⟩
    rintro ⟨z, hz⟩
    apply hndiv0
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i₀
    refine ⟨z - y, ?_⟩
    have h1 := hfg x hx i₀
    rw [hz] at h1
    linear_combination -h1 + hy
  exact ⟨U, hU, hx₀U, m, g, hgU, hfg, hprim⟩

/-- Scaling any nonzero vector in `K³` into a primitive vector in `R³`. -/
lemma exists_primitive_rep {π : R} (hπ : Irreducible π) (p : Fin 3 → K) (hp : p ≠ 0) :
    ∃ (c : Kˣ) (q : Fin 3 → R),
      (∃ i, IsUnit (q i)) ∧ ∀ i, algebraMap R K (q i) = c * p i := by
  have hfrac : ∀ i, ∃ a b : R, b ≠ 0 ∧ p i = algebraMap R K a / algebraMap R K b := fun i => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (p i)
    refine ⟨a, b, nonZeroDivisors.ne_zero b.2, ?_⟩
    have hb : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero b.2)
    field_simp [hb]; exact hab.symm
  let B : R := ∏ i : Fin 3, (hfrac i).choose_spec.choose
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hfrac i).choose_spec.choose_spec.1
  have hBK : algebraMap R K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hB
  have hint : ∀ i, ∃ r : R, algebraMap R K r = algebraMap R K B * p i := fun i => by
    let a := (hfrac i).choose
    let b := (hfrac i).choose_spec.choose
    have hdiv : b ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨a * d, ?_⟩
    rw [map_mul, hd, map_mul, (hfrac i).choose_spec.choose_spec.2]
    have hb : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hfrac i).choose_spec.choose_spec.1
    field_simp [hb]; ring
  let r : Fin 3 → R := fun i => (hint i).choose
  have hr : r ≠ 0 := by
    intro h0; apply hp; ext i
    have := (hint i).choose_spec
    rw [show r i = 0 from congrFun h0 i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hBK
  -- Pull out minimum π-adic exponent of `r`.
  have hval : ∀ i, r i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), r i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  let I : Finset (Fin 3) := Finset.univ.filter fun i => r i ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by by_contra h; push_neg at h; exact hr (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : r i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv : ∀ i, ∃ q : R, r i = π ^ m * q := fun i => by
    by_cases hi : r i = 0
    · exact ⟨0, by simp [hi]⟩
    · obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      have hle := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact ⟨(u : R) * π ^ (deg i - m), by
        rw [hu, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hle]⟩
  let q : Fin 3 → R := fun i => (hdiv i).choose
  have hπK : algebraMap R K (π ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
  refine ⟨Units.mk0 (algebraMap R K B / algebraMap R K (π ^ m)) (div_ne_zero hBK hπK), q, ?_, ?_⟩
  · refine ⟨i₀, ?_⟩
    have hi₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    have hq0 : q i₀ = u := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      rw [← (hdiv i₀).choose_spec, hu, mul_comm]
    rw [hq0]; exact u.isUnit
  · intro i
    simp only [Units.val_mk0]
    field_simp [hπK]
    have h1 := (hint i).choose_spec
    rw [(hdiv i).choose_spec, map_mul] at h1
    exact h1

end DVR

/-! ### Section 3: Projective curve topology (both `S_K` and `S_𝒪`) -/

section TopCurve
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- For an elliptic Weierstrass curve over a field, every nonzero solution is nonsingular. -/
lemma nonsingular_of_wPoly_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    [W.IsElliptic] {p : Fin 3 → k} (hp : p ≠ 0) (heq : wPoly W p = 0) :
    W.Nonsingular p := by
  -- Bridges `wPoly` to Mathlib's `Projective.Nonsingular` for elliptic curves.
  rw [WeierstrassCurve.Projective.nonsingular_iff]
  exact ⟨by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using heq,
    WeierstrassCurve.Projective.polynomial_ne_zero_of_isElliptic W hp heq⟩

/-- Nonzero solutions of `W` over `K`. -/
abbrev SK (W : WeierstrassCurve.Projective K) := {p : Fin 3 → K // p ≠ 0 ∧ wPoly W p = 0}

/-- Primitive solutions of `W₀` over `R`. -/
abbrev SR (W₀ : WeierstrassCurve.Projective R) :=
  {p : Fin 3 → R // (∃ i, IsUnit (p i)) ∧ wPoly W₀ p = 0}

def toPtK (W : WeierstrassCurve.Projective K) [W.IsElliptic] (p : SK W) : W.Point :=
  ⟨⟦p.1⟧, nonsingular_of_wPoly_zero W p.2.1 p.2.2⟩

def toPtR (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (p : SR W₀) : (W₀.map (algebraMap R K)).Point :=
  toPtK (W₀.map (algebraMap R K))
    ⟨fun i => algebraMap R K (p.1 i),
     by
       obtain ⟨i, hi⟩ := p.2.1
       intro h0
       have := congrFun h0 i
       exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero this,
     by rw [wPoly_map, p.2.2, map_zero]⟩

/-- Quotient topology on `W.Point` induced from `SK W`. -/
def projTop (W : WeierstrassCurve.Projective K) [W.IsElliptic] : TopologicalSpace W.Point :=
  TopologicalSpace.coinduced (toPtK W) inferInstance

/-- Quotient topology on `(W₀.map ι).Point` induced from `SR W₀`. -/
def intTop (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    TopologicalSpace (W₀.map (algebraMap R K)).Point :=
  TopologicalSpace.coinduced (toPtR (K := K) W₀) inferInstance

lemma toPtR_surjective {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    Function.Surjective (toPtR (K := K) W₀) := by
  intro P
  obtain ⟨p, hp⟩ := Quotient.exists_rep P.point
  have hns : (W₀.map (algebraMap R K)).Nonsingular p := by
    have := P.nonsingular; rw [← hp] at this; exact this
  have hp0 : p ≠ 0 := by
    intro h0; exact hns.ne_zero h0
  have hpW : wPoly (W₀.map (algebraMap R K)) p = 0 := by
    simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1
  obtain ⟨c, q, hprim, hq⟩ := exists_primitive_rep hπ p hp0
  have hqW : wPoly W₀ q = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, ← wPoly_map, show (fun i => algebraMap R K (q i)) = fun i => (c : K) * p i
        from funext hq, wPoly_smul, hpW, mul_zero]
  refine ⟨⟨q, hprim, hqW⟩, ?_⟩
  apply WeierstrassCurve.Projective.Point.ext
  change ⟦fun i => algebraMap R K (q i)⟧ = P.point
  rw [← hp]; apply Quotient.sound
  exact ⟨c, funext hq⟩

lemma toPtR_eq_iff (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (s₁ s₂ : SR W₀) :
    toPtR (K := K) W₀ s₁ = toPtR (K := K) W₀ s₂ ↔
      ∃ u : Rˣ, ∀ i, s₂.1 i = (u : R) * s₁.1 i := by
  constructor
  · intro h
    have hpt : (⟦fun i => algebraMap R K (s₁.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
        ⟦fun i => algebraMap R K (s₂.1 i)⟧ := congrArg WeierstrassCurve.Projective.Point.point h
    obtain ⟨c, hc⟩ := Quotient.exact hpt
    obtain ⟨i₁, hi₁⟩ := s₁.2.1
    obtain ⟨i₂, hi₂⟩ := s₂.2.1
    let a : R := s₂.1 i₁ * (hi₁.unit⁻¹ : Rˣ)
    let b : R := s₁.1 i₂ * (hi₂.unit⁻¹ : Rˣ)
    have h1 : algebraMap R K a = c := by
      have hc1 : (c : K) * algebraMap R K (s₁.1 i₁) = algebraMap R K (s₂.1 i₁) :=
        (congrFun hc i₁).symm
      have hne1 : algebraMap R K (s₁.1 i₁) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₁.unit).ne_zero
      change algebraMap R K (s₂.1 i₁ * ↑hi₁.unit⁻¹) = c
      rw [map_mul, ← hc1]
      field_simp [hne1]
      simp [map_units_inv]
    have h2 : algebraMap R K b = (c⁻¹ : Kˣ) := by
      have hc2 : (c : K) * algebraMap R K (s₁.1 i₂) = algebraMap R K (s₂.1 i₂) :=
        (congrFun hc i₂).symm
      have hne2 : algebraMap R K (s₂.1 i₂) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₂.unit).ne_zero
      change algebraMap R K (s₁.1 i₂ * ↑hi₂.unit⁻¹) = (c : K)⁻¹
      rw [map_mul, ← hc2]
      field_simp [c.ne_zero, hne2]
      simp [map_units_inv]
    have hab : a * b = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_one, h1, h2, mul_inv_cancel₀ c.ne_zero]
    let u : Rˣ := ⟨a, b, hab, by rw [mul_comm, hab]⟩
    refine ⟨u, fun i => ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul]; change algebraMap R K (s₂.1 i) = algebraMap R K a * algebraMap R K (s₁.1 i)
    rw [h1]; exact (congrFun hc i).symm
  · rintro ⟨u, hu⟩
    apply WeierstrassCurve.Projective.Point.ext
    apply Quotient.sound
    refine ⟨Units.map (algebraMap R K).toMonoidHom u, funext fun i => ?_⟩
    simp [hu i, map_mul]

lemma compactSpace_SR {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R) :
    CompactSpace (SR W₀) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsClosed {p : Fin 3 → R | ∃ i, IsUnit (p i)} := by
    have : {p : Fin 3 → R | ∃ i, IsUnit (p i)} =
        ⋃ i : Fin 3, (fun p : Fin 3 → R => p i) ⁻¹' {x : R | IsUnit x} := by ext p; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => (isClosed_isUnit hπ).preimage (continuous_apply i)
  have h2 : IsClosed {p : Fin 3 → R | wPoly W₀ p = 0} :=
    isClosed_eq (by unfold wPoly; fun_prop) continuous_const
  exact (h1.inter h2).isCompact

lemma isClosedMap_toPtR {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsClosedMap (SR W₀) (W₀.map (algebraMap R K)).Point _ (intTop (K := K) W₀)
      (toPtR (K := K) W₀) := by
  letI := intTop (K := K) W₀
  intro C hC
  change IsClosed (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  let Uset : Set R := {x : R | IsUnit x}
  have hUcomp : IsCompact Uset := (isClosed_isUnit hπ).isCompact
  let act : R × (Fin 3 → R) → Fin 3 → R := fun p i => p.1 * p.2 i
  have hact_cont : Continuous act :=
    continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  have hpre : Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C)) =
      act '' (Uset ×ˢ (Subtype.val '' C)) := by
    ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Uset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s₂, ⟨s₁, hs₁C, heq⟩, rfl⟩
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s₁ s₂).mp heq
      exact ⟨((u : R), s₁.1), ⟨u.isUnit, s₁, hs₁C, rfl⟩, funext fun i => (hu i).symm⟩
    · rintro ⟨⟨a, p₁⟩, ⟨ha, s₁, hs₁C, rfl⟩, rfl⟩
      let u : Rˣ := ha.unit
      have hprim : ∃ i, IsUnit (act (a, s₁.1) i) :=
        let ⟨i, hi⟩ := s₁.2.1; ⟨i, ha.mul hi⟩
      have heqW : wPoly W₀ (act (a, s₁.1)) = 0 := by
        change wPoly W₀ (fun i => a * s₁.1 i) = 0; rw [wPoly_smul, s₁.2.2, mul_zero]
      refine ⟨⟨act (a, s₁.1), hprim, heqW⟩, ⟨s₁, hs₁C, ?_⟩, rfl⟩
      exact (toPtR_eq_iff (K := K) W₀ s₁ ⟨act (a, s₁.1), hprim, heqW⟩).mpr
        ⟨u, fun i => rfl⟩
  have hcl : IsClosed (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [hpre]
    exact (hUcomp.prod (hC.isCompact.image continuous_subtype_val)).image hact_cont |>.isClosed
  have : toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C) =
      Subtype.val ⁻¹' (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  rw [this]
  exact hcl.preimage continuous_subtype_val

lemma compactSpace_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @CompactSpace (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  refine ⟨by
    rw [← (toPtR_surjective (K := K) hπ W₀).range_eq]
    exact isCompact_range continuous_coinduced_rng⟩

lemma t2Space_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @T2Space (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  have hcl := isClosedMap_toPtR (K := K) hπ W₀
  have hq : Continuous (toPtR (K := K) W₀) := continuous_coinduced_rng
  refine ⟨fun x y hxy => ?_⟩
  have hFx : IsClosed (toPtR (K := K) W₀ ⁻¹' {x}) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ x
    exact isClosed_singleton.preimage hq
  -- Prove `{x}` is closed using `hcl` on `{s}`:
  have hxs : IsClosed ({x} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ x
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hys : IsClosed ({y} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ y
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hdisj : Disjoint (toPtR (K := K) W₀ ⁻¹' {x}) (toPtR (K := K) W₀ ⁻¹' {y}) :=
    Set.disjoint_left.mpr fun s hsx hsy => hxy (hsx.symm.trans hsy)
  obtain ⟨U, V, hU, hV, hUx, hVy, hUV⟩ :=
    normal_separation (hxs.preimage hq) (hys.preimage hq) hdisj
  let U' := (toPtR (K := K) W₀ '' Uᶜ)ᶜ
  let V' := (toPtR (K := K) W₀ '' Vᶜ)ᶜ
  refine ⟨U', V', (hcl Uᶜ hU.isClosed_compl).isOpen_compl, (hcl Vᶜ hV.isClosed_compl).isOpen_compl,
    ?_, ?_, ?_⟩
  · rintro ⟨s, hsU, rfl⟩; exact hsU (hUx rfl)
  · rintro ⟨s, hsV, rfl⟩; exact hsV (hVy rfl)
  · refine Set.disjoint_left.mpr fun z hzU hzV => ?_
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ z
    have hsU : s ∈ U := by by_contra h; exact hzU ⟨s, h, rfl⟩
    have hsV : s ∈ V := by by_contra h; exact hzV ⟨s, h, rfl⟩
    exact Set.disjoint_left.mp hUV hsU hsV

/-- `intTop = projTop` once `R` is an open subring of `K` and `algebraMap R K` is an embedding. -/
lemma intTop_eq_projTop {π : R} (hπ : Irreducible π)
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    intTop (K := K) W₀ = projTop (W₀.map (algebraMap R K)) := by
  let W := W₀.map (algebraMap R K)
  apply le_antisymm
  · -- `projTop ≤ intTop`: `toPtK W` is continuous into `intTop` via local rescaling.
    change @Continuous (SK W) W.Point _ (intTop (K := K) W₀) (toPtK W)
    rw [continuous_iff_continuousAt]
    intro p₀
    -- Scale `p₀` into `R³` by a fixed power `π^M`.
    obtain ⟨c, q₀, _, hq₀⟩ := exists_primitive_rep hπ p₀.1 p₀.2.1
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (c : K)
    obtain ⟨k, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero b.2) hπ
    -- Simpler: pick `M` directly so `algebraMap R K (π^M) * p₀.1 i ∈ range (algebraMap R K)`.
    have hmul : ∀ i, ∃ M : ℕ, algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := by
      intro i
      obtain ⟨⟨ai, bi⟩, hbi⟩ := IsLocalization.surj (nonZeroDivisors R) (p₀.1 i)
      obtain ⟨ki, ui, hbi'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero bi.2) hπ
      refine ⟨ki, ai * (ui⁻¹ : Rˣ), ?_⟩
      have hne_u : algebraMap R K (ui : R) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom ui).ne_zero
      rw [map_mul, show algebraMap R K (π ^ ki) * p₀.1 i =
          algebraMap R K (ui⁻¹ : Rˣ) * (algebraMap R K (bi : R) * p₀.1 i) by
        rw [hbi', map_mul, map_units_inv]; field_simp [hne_u]]
      rw [mul_comm (algebraMap R K (bi : R)) (p₀.1 i), hbi, map_units_inv]
      field_simp [hne_u]
    let M : ℕ := max ((hmul 0).choose) (max ((hmul 1).choose) ((hmul 2).choose))
    have hM_mem : ∀ i : Fin 3,
        algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := fun i => by
      have hle : (hmul i).choose ≤ M := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨r, hr⟩ := (hmul i).choose_spec
      refine ⟨π ^ (M - (hmul i).choose) * r, ?_⟩
      rw [map_mul, hr, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
    let V : Set (SK W) :=
      ⋂ i : Fin 3, (fun p : SK W => algebraMap R K (π ^ M) * p.1 i) ⁻¹'
        Set.range (algebraMap R K)
    have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
      hopen.preimage (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    have hp₀V : p₀ ∈ V := Set.mem_iInter.mpr hM_mem
    let F : V → Fin 3 → R := fun p i => (Set.mem_iInter.mp p.2 i).choose
    have hF_spec : ∀ p : V, ∀ i : Fin 3,
        algebraMap R K (F p i) = algebraMap R K (π ^ M) * p.1.1 i :=
      fun p i => (Set.mem_iInter.mp p.2 i).choose_spec
    have hF_cont : Continuous F := continuous_pi fun i => by
      rw [hemb.continuous_iff]
      have : (algebraMap R K ∘ fun p : V => F p i) =
          fun p : V => algebraMap R K (π ^ M) * p.1.1 i := funext fun p => hF_spec p i
      rw [this]
      exact continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
    have hF_ne : F ⟨p₀, hp₀V⟩ ≠ 0 := by
      intro h0; apply p₀.2.1; ext i
      have := hF_spec ⟨p₀, hp₀V⟩ i
      rw [show F ⟨p₀, hp₀V⟩ i = 0 from congrFun h0 i, map_zero] at this
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      exact (mul_eq_zero.mp this.symm).resolve_left hπM
    obtain ⟨U, hU, hp₀U, m, g, hgU, hfg, hprim⟩ :=
      exists_open_nhd_primitive hπ F hF_cont ⟨p₀, hp₀V⟩ hF_ne
    let U' : Set (SK W) := Subtype.val '' U
    have hU' : IsOpen U' := hV.isOpenMap_subtype_val U hU
    have hp₀U' : p₀ ∈ U' := ⟨⟨p₀, hp₀V⟩, hp₀U, rfl⟩
    let gSR : U → SR W₀ := fun p =>
      ⟨g p.1, hprim p.1 p.2, by
        apply IsFractionRing.injective R K; rw [map_zero, ← wPoly_map]
        have hπm : algebraMap R K (π ^ m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
        have hscale : (fun i => algebraMap R K (π ^ m) * algebraMap R K (g p.1 i)) =
            fun i => algebraMap R K (π ^ M) * p.1.1.1 i := funext fun i => by
          rw [← map_mul, ← hfg p.1 p.2 i, hF_spec p.1 i]
        have h0 : algebraMap R K (π ^ m) ^ 3 * wPoly W (fun i => algebraMap R K (g p.1 i)) = 0 := by
          rw [← wPoly_smul, hscale, wPoly_smul, p.1.1.2.2, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hπm)⟩
    have hgSR_cont : Continuous gSR := (continuousOn_iff_continuous_restrict.mp hgU).subtype_mk _
    have hagree : ∀ p : U, toPtK W p.1.1 = toPtR (K := K) W₀ (gSR p) := fun p => by
      apply WeierstrassCurve.Projective.Point.ext; apply Quotient.sound
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      have hπm : algebraMap R K (π ^ m) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
      refine ⟨Units.mk0 (algebraMap R K (π ^ m) / algebraMap R K (π ^ M))
        (div_ne_zero hπm hπM), funext fun i => ?_⟩
      simp only [Units.val_mk0]; field_simp [hπM]
      rw [← map_mul, ← hfg p.1 p.2 i, hF_spec p.1 i]
    have hcont_on : @ContinuousOn (SK W) W.Point _ (intTop (K := K) W₀) (toPtK W) U' := by
      letI := intTop (K := K) W₀
      have e : U' ≃ₜ U :=
        { toFun := fun p => ⟨⟨p.1, let ⟨q, _, hq⟩ := p.2; hq ▸ q.2⟩,
            by obtain ⟨q, hqU, hq⟩ := p.2; exact (show (⟨p.1, _⟩ : V) = q from Subtype.ext hq.symm) ▸ hqU⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      rw [continuousOn_iff_continuous_restrict]
      have : U'.restrict (toPtK W) = (toPtR (K := K) W₀ ∘ gSR) ∘ e :=
        funext fun p => hagree (e p)
      rw [this]
      exact (continuous_coinduced_rng.comp hgSR_cont).comp e.continuous
    exact @ContinuousOn.continuousAt _ _ _ (intTop (K := K) W₀) _ _ _ hcont_on (hU'.mem_nhds hp₀U')
  · -- `intTop ≤ projTop`: `toPtR = toPtK ∘ incl` is continuous into `projTop`.
    change @Continuous (SR W₀) W.Point _ (projTop W) (toPtR (K := K) W₀)
    have hincl : Continuous (fun s : SR W₀ =>
        (⟨fun i => algebraMap R K (s.1 i), _, _⟩ : SK W)) :=
      (continuous_pi fun i => hemb.continuous.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    exact continuous_coinduced_rng.comp hincl

/-- A linear shift `shiftVec r t` is a homeomorphism for `projTop`. -/
lemma continuous_shiftPts (W : WeierstrassCurve.Projective K) [W.IsElliptic] (r t : K)
    [(shiftW W r t).IsElliptic] :
    @Continuous W.Point (shiftW W r t).Point (projTop W) (projTop (shiftW W r t))
      (fun P => ⟨⟦shiftVec r t (Quotient.out P.point)⟧, by
        have hns := P.nonsingular; rw [← Quotient.out_eq P.point] at hns
        have h0 : shiftVec r t (Quotient.out P.point) ≠ 0 := by
          intro h; apply hns.ne_zero
          rw [← shiftVec_inv r t (Quotient.out P.point), h]; ext i; fin_cases i <;> simp [shiftVec]
        exact nonsingular_of_wPoly_zero _ h0 (by
          rw [wPoly_shiftVec]
          simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1)⟩) := by
  letI := projTop W
  letI := projTop (shiftW W r t)
  rw [continuous_coinduced_dom]
  let f : SK W → SK (shiftW W r t) := fun p =>
    ⟨shiftVec r t p.1,
     fun h => p.2.1 (by rw [← shiftVec_inv r t p.1, h]; ext i; fin_cases i <;> simp [shiftVec]),
     by rw [wPoly_shiftVec, p.2.2]⟩
  have hf : Continuous f :=
    (continuous_pi fun i => by fin_cases i <;> simp [shiftVec] <;> fun_prop).subtype_mk _
  have heq : (fun p : SK W => (⟨⟦shiftVec r t (Quotient.out (toPtK W p).point)⟧, _⟩ :
      (shiftW W r t).Point)) = toPtK (shiftW W r t) ∘ f := by
    ext p
    apply WeierstrassCurve.Projective.Point.ext
    obtain ⟨c, hc⟩ := Quotient.exact (Quotient.out_eq (toPtK W p).point)
    apply Quotient.sound
    refine ⟨c, funext fun i => ?_⟩
    have := fun j => congrFun hc j
    fin_cases i <;> simp [f, shiftVec, ← this 0, ← this 1, ← this 2] <;> ring
  rw [heq]
  exact continuous_coinduced_rng.comp hf

/-- Continuous maps into `SK W` compose with `toPtK W` to give continuous maps into `projTop W`. -/
lemma continuousAt_toPtK_of_formula {X : Type*} [TopologicalSpace X]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic]
    {f : X → W.Point} {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (F : X → Fin 3 → K) (hF : ContinuousOn F U)
    (hFne : ∀ x ∈ U, F x ≠ 0) (hFW : ∀ x ∈ U, wPoly W (F x) = 0)
    (hagree : ∀ x ∈ U, (f x).point = ⟦F x⟧) :
    @ContinuousAt X W.Point _ (projTop W) f x₀ := by
  letI := projTop W
  have hco : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_restrict]
    let FU : U → SK W := fun x => ⟨F x.1, hFne x.1 x.2, hFW x.1 x.2⟩
    have hFU : Continuous FU := (continuousOn_iff_continuous_restrict.mp hF).subtype_mk _
    have heq : U.restrict f = toPtK W ∘ FU :=
      funext fun x => WeierstrassCurve.Projective.Point.ext (hagree x.1 x.2)
    rw [heq]
    exact continuous_coinduced_rng.comp hFU
  exact hco.continuousAt (hU.mem_nhds hx₀)


end TopCurve

/-! ### Section 4 (Gemini ASK-1b): chord identity + the line through P, Q, -(P+Q) -/

/-- Chord-line cubic identity: if `P₁ = (x₁, y₁)`, `P₂ = (x₂, y₂)` lie on `W` with `x₁ ≠ x₂`,
    then the chord-formula third point `(x₃, y₃')` lies on `W`. -/
lemma wPoly_chord_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    {x₁ y₁ x₂ y₂ : k} (h1 : wPoly W ![x₁, y₁, 1] = 0) (h2 : wPoly W ![x₂, y₂, 1] = 0)
    (hx : x₁ ≠ x₂) :
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 + W.a₁ * lam - W.a₂ - x₁ - x₂
    let y₃' := lam * (x₃ - x₁) + y₁
    wPoly W ![x₃, y₃', 1] = 0 := by
  intro lam x₃ y₃'
  set nu := y₁ - lam * x₁
  have hl1 : y₁ = lam * x₁ + nu := by simp [nu]
  have hl2 : y₂ = lam * x₂ + nu := by
    simp only [nu, lam]; field_simp [sub_ne_zero.mpr hx]; ring
  have hsub : ∀ x : k, wPoly W ![x, lam * x + nu, 1] =
      -(x ^ 3 - (lam ^ 2 + W.a₁ * lam - W.a₂) * x ^ 2 +
        (W.a₄ - W.a₁ * nu - W.a₃ * lam - 2 * lam * nu) * x + (W.a₆ - W.a₃ * nu - nu ^ 2)) :=
    fun x => by simp [wPoly]; ring
  have hP1 : wPoly W ![x₁, lam * x₁ + nu, 1] = 0 := by rwa [← hl1]
  have hP2 : wPoly W ![x₂, lam * x₂ + nu, 1] = 0 := by rwa [← hl2]
  set b := -(lam ^ 2 + W.a₁ * lam - W.a₂)
  set c := W.a₄ - W.a₁ * nu - W.a₃ * lam - 2 * lam * nu
  have hd : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + b * (x₁ + x₂) + c = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    rw [zero_mul, hsub x₁] at *; rw [hsub x₂] at hP2; linear_combination -(hP1 - hP2)
  have hfac : ∀ x : k, wPoly W ![x, lam * x + nu, 1] - wPoly W ![x₁, lam * x₁ + nu, 1] =
      -(x - x₁) * ((x - x₂) * (x - x₃) + (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + b * (x₁ + x₂) + c)) := by
    intro x; rw [hsub x, hsub x₁]; simp [x₃, b, c]; ring
  have hy3 : y₃' = lam * x₃ + nu := by simp [y₃', nu]; ring
  rw [hy3, show wPoly W ![x₃, lam * x₃ + nu, 1] =
      wPoly W ![x₃, lam * x₃ + nu, 1] - wPoly W ![x₁, lam * x₁ + nu, 1] by rw [hP1, sub_zero],
      hfac x₃, hd]; ring

/-- Over a field `k`, for `P, Q ∈ W.Point` nonzero with `P + Q ≠ 0`:
    - any line through `p, q` (when `P ≠ Q`) passes through `r` representing `-(P + Q)`;
    - the tangent line `wGrad W p` (when `P = Q`) passes through `r` representing `-(2P)`. -/
lemma line_passes_through_neg_add {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    [W.IsElliptic] {P Q : W.Point} {p q r : Fin 3 → k}
    (hp : P.point = ⟦p⟧) (hq : Q.point = ⟦q⟧) (hr : (-(P + Q)).point = ⟦r⟧)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hPQ0 : P + Q ≠ 0) :
    (P ≠ Q → ∀ ℓ : Fin 3 → k, dot3 ℓ p = 0 → dot3 ℓ q = 0 → dot3 ℓ r = 0) ∧
    (P = Q → dot3 (wGrad W p) r = 0) := by
  have hp2 : p 2 ≠ 0 := by
    intro hz; apply hP0; apply WeierstrassCurve.Projective.Point.ext
    have hns : W.Nonsingular p := hp ▸ P.nonsingular
    have hx : p 0 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp
      (neg_eq_zero.mp (by simpa [wPoly, WeierstrassCurve.Projective.equation_iff, hz] using hns.1))
    have hy : p 1 ≠ 0 := fun hy0 => hns.ne_zero (by ext i; fin_cases i <;> assumption)
    rw [hp, WeierstrassCurve.Projective.Point.zero_point]
    exact Quotient.sound ⟨Units.mk0 (p 1)⁻¹ (inv_ne_zero hy), funext fun i => by
      fin_cases i <;> simp [hx, hz, inv_mul_cancel₀ hy]⟩
  have hq2 : q 2 ≠ 0 := by
    intro hz; apply hQ0; apply WeierstrassCurve.Projective.Point.ext
    have hns : W.Nonsingular q := hq ▸ Q.nonsingular
    have hx : q 0 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp
      (neg_eq_zero.mp (by simpa [wPoly, WeierstrassCurve.Projective.equation_iff, hz] using hns.1))
    have hy : q 1 ≠ 0 := fun hy0 => hns.ne_zero (by ext i; fin_cases i <;> assumption)
    rw [hq, WeierstrassCurve.Projective.Point.zero_point]
    exact Quotient.sound ⟨Units.mk0 (q 1)⁻¹ (inv_ne_zero hy), funext fun i => by
      fin_cases i <;> simp [hx, hz, inv_mul_cancel₀ hy]⟩
  set x₁ := p 0 / p 2; set y₁ := p 1 / p 2
  set x₂ := q 0 / q 2; set y₂ := q 1 / q 2
  have hscale_p : ∀ i, p i = p 2 * ![x₁, y₁, 1] i := fun i => by
    fin_cases i <;> simp [x₁, y₁] <;> field_simp [hp2]
  have hscale_q : ∀ i, q i = q 2 * ![x₂, y₂, 1] i := fun i => by
    fin_cases i <;> simp [x₂, y₂] <;> field_simp [hq2]
  have hWp : wPoly W ![x₁, y₁, 1] = 0 := by
    have h0 : wPoly W p = 0 := by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using (hp ▸ P.nonsingular).1
    have := wPoly_smul W (p 2) ![x₁, y₁, 1]
    rw [show (fun i => p 2 * ![x₁, y₁, 1] i) = p from (funext hscale_p).symm, h0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 3 hp2)
  have hWq : wPoly W ![x₂, y₂, 1] = 0 := by
    have h0 : wPoly W q = 0 := by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using (hq ▸ Q.nonsingular).1
    have := wPoly_smul W (q 2) ![x₂, y₂, 1]
    rw [show (fun i => q 2 * ![x₂, y₂, 1] i) = q from (funext hscale_q).symm, h0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 3 hq2)
  constructor
  · intro hne ℓ hℓp hℓq
    have hxne : x₁ ≠ x₂ := by
      intro hx
      have : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) = 0 := by
        simp [wPoly, hx] at hWp hWq; linear_combination hWp - hWq
      rcases mul_eq_zero.mp this with hy | hneg
      · apply hne; apply WeierstrassCurve.Projective.Point.ext; rw [hp, hq]
        exact Quotient.sound ⟨Units.mk0 (q 2 / p 2) (div_ne_zero hq2 hp2), funext fun i => by
          rw [hscale_p i, hscale_q i, hx, sub_eq_zero.mp hy]; field_simp [hp2]⟩
      · apply hPQ0
        exact WeierstrassCurve.Projective.Point.add_of_Y_eq hp hq hp2 hq2 hx (by linear_combination hneg)
    set lam := (y₁ - y₂) / (x₁ - x₂); set nu := y₁ - lam * x₁
    set x₃ := lam ^ 2 + W.a₁ * lam - W.a₂ - x₁ - x₂; set y₃' := lam * x₃ + nu
    have hr_pt : (-(P + Q)).point = ⟦![x₃, y₃', 1]⟧ := by
      rw [WeierstrassCurve.Projective.Point.neg_point,
          WeierstrassCurve.Projective.Point.add_of_X_ne hp hq hp2 hq2 hxne]
      exact Quotient.sound ⟨1, funext fun i => by fin_cases i <;> simp [x₃, y₃', nu, lam] <;> ring⟩
    obtain ⟨c, hc⟩ := Quotient.exact (hr_pt.symm.trans hr)
    have hℓ_aff_p : dot3 ![lam, -1, nu] ![x₁, y₁, 1] = 0 := by simp [dot3, nu]; ring
    have hℓ_aff_q : dot3 ![lam, -1, nu] ![x₂, y₂, 1] = 0 := by
      simp [dot3, nu, lam]; field_simp [sub_ne_zero.mpr hxne]; ring
    have hℓ_aff_r : dot3 ![lam, -1, nu] ![x₃, y₃', 1] = 0 := by simp [dot3, y₃']; ring
    have hind : cross3 p q ≠ 0 := by
      intro h0; have := congrFun h0 1
      simp [cross3, hscale_p 0, hscale_p 2, hscale_q 0, hscale_q 2] at this
      apply hxne; linear_combination -(mul_eq_zero.mp (by linear_combination this :
        p 2 * q 2 * (x₂ - x₁) = 0)).resolve_left (mul_ne_zero hp2 hq2)
    have hℓ_aff_p' : dot3 ![lam, -1, nu] p = 0 := by
      rw [show p = fun i => p 2 * ![x₁, y₁, 1] i from funext hscale_p]; simp [dot3] at hℓ_aff_p ⊢; linear_combination p 2 * hℓ_aff_p
    have hℓ_aff_q' : dot3 ![lam, -1, nu] q = 0 := by
      rw [show q = fun i => q 2 * ![x₂, y₂, 1] i from funext hscale_q]; simp [dot3] at hℓ_aff_q ⊢; linear_combination q 2 * hℓ_aff_q
    by_cases hℓ0 : ℓ = 0
    · simp [dot3, hℓ0]
    · obtain ⟨t, _, ht⟩ := eq_smul_of_dot3_eq_zero_ne hind hℓp hℓq hℓ0 hℓ_aff_p' hℓ_aff_q'
        (by intro h; have := congrFun h 1; norm_num at this)
      have : r = fun i => (c : k) * ![x₃, y₃', 1] i := funext fun i => (congrFun hc i).symm
      rw [this, show dot3 ℓ (fun i => (c : k) * ![x₃, y₃', 1] i) =
          t * (c : k) * dot3 ![lam, -1, nu] ![x₃, y₃', 1] by simp [dot3, ht]; ring,
          hℓ_aff_r, mul_zero]
  · intro heq
    have h2y : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := fun h0 => hPQ0 (by
      rw [← heq]; exact WeierstrassCurve.Projective.Point.add_of_Y_eq hp hp hp2 hp2 rfl (by linear_combination h0))
    set lam := (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (2 * y₁ + W.a₁ * x₁ + W.a₃)
    set nu := y₁ - lam * x₁
    set x₃ := lam ^ 2 + W.a₁ * lam - W.a₂ - x₁ - x₁; set y₃' := lam * x₃ + nu
    have hr_pt : (-(P + Q)).point = ⟦![x₃, y₃', 1]⟧ := by
      rw [← heq, WeierstrassCurve.Projective.Point.neg_point,
          WeierstrassCurve.Projective.Point.add_self_of_Y_ne hp hp2 h2y]
      exact Quotient.sound ⟨1, funext fun i => by fin_cases i <;> simp [x₃, y₃', nu, lam] <;> ring⟩
    obtain ⟨c, hc⟩ := Quotient.exact (hr_pt.symm.trans hr)
    have hr_eq : r = fun i => (c : k) * ![x₃, y₃', 1] i := funext fun i => (congrFun hc i).symm
    have hg_scale : ∀ i, wGrad W p i = p 2 ^ 2 * wGrad W ![x₁, y₁, 1] i := fun i => by
      rw [show p = fun j => p 2 * ![x₁, y₁, 1] j from funext hscale_p]
      fin_cases i <;> simp [wGrad] <;> ring
    have heul : dot3 (wGrad W ![x₁, y₁, 1]) ![x₁, y₁, 1] = 0 := by rw [euler_wPoly, hWp, mul_zero]
    rw [hr_eq, show dot3 (wGrad W p) (fun i => (c : k) * ![x₃, y₃', 1] i) =
        p 2 ^ 2 * (c : k) * dot3 (wGrad W ![x₁, y₁, 1]) ![x₃, y₃', 1] by
          simp [dot3, hg_scale]; ring]
    have htan : dot3 (wGrad W ![x₁, y₁, 1]) ![x₃, y₃', 1] = 0 := by
      have : wGrad W ![x₁, y₁, 1] 0 + lam * wGrad W ![x₁, y₁, 1] 1 = 0 := by
        simp [wGrad, lam]; field_simp [h2y]; ring
      have : dot3 (wGrad W ![x₁, y₁, 1]) ![x₃, y₃', 1] -
          dot3 (wGrad W ![x₁, y₁, 1]) ![x₁, y₁, 1] =
          (x₃ - x₁) * (wGrad W ![x₁, y₁, 1] 0 + lam * wGrad W ![x₁, y₁, 1] 1) := by
        simp [dot3, y₃', nu]; ring
      rw [heul, sub_zero, ‹wGrad W ![x₁, y₁, 1] 0 + lam * _ = 0›, mul_zero] at this
      exact this
    rw [htan, mul_zero]


end Q4aProof
