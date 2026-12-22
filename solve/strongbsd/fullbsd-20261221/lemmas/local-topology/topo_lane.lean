import Mathlib

/-! TOPOLOGY LANE (Obligation Master, /kbk process 12-21 round 2): the parent's kernel-clean Q4aProof block
    (RS26a section Q4aPaste) + Gemini v2 Sections 2-3 (DVR topology, projective curve topology).
    Target holes: Q4a_compact, Q4a_topology, Q4a_sep_continuous_add, Q4a_E0_open. Plain Mathlib d13f23b7. -/

section Q4aPaste
open scoped Classical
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
  fin_cases i <;> simp [wGrad, map_ofNat] <;> ring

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
  · -- ∂X(p) = ∂X(p') + a₁·∂Y(p) and ∂Y(p) = -∂Y(p')
    first
      | linear_combination e0 - W.a₁ * e1
      | linear_combination -e0 + W.a₁ * e1
      | linear_combination e0 + W.a₁ * e1
      | linear_combination -e0 - W.a₁ * e1
  · linear_combination -e1
  · -- ∂Z(p) = ∂Z(p') + a₃·∂Y(p)
    first
      | linear_combination e2 - W.a₃ * e1
      | linear_combination -e2 + W.a₃ * e1
      | linear_combination e2 + W.a₃ * e1
      | linear_combination -e2 - W.a₃ * e1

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
    have c0 : cross3 p v 0 = p 1 * v 2 - p 2 * v 1 := rfl
    have c1 : cross3 p v 1 = p 2 * v 0 - p 0 * v 2 := rfl
    have c2 : cross3 p v 2 = p 0 * v 1 - p 1 * v 0 := rfl
    -- w ⊥ p, v forces w ∥ p × v: each 2x2 minor is a combination of w·p and w·v
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => rw [c0, c1]; linear_combination (p 2) * hwv - (v 2) * hwp
    | 1, 0 => rw [c0, c1]; linear_combination (v 2) * hwp - (p 2) * hwv
    | 0, 2 => rw [c0, c2]; linear_combination (v 1) * hwp - (p 1) * hwv
    | 2, 0 => rw [c0, c2]; linear_combination (p 1) * hwv - (v 1) * hwp
    | 1, 2 => rw [c1, c2]; linear_combination (p 0) * hwv - (v 0) * hwp
    | 2, 1 => rw [c1, c2]; linear_combination (v 0) * hwp - (p 0) * hwv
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
    have h0' : wGrad W' r' = 0 := by
      ext i
      have hd : dot3 (wGrad W' r') (shiftVec a b (shiftVec (-a) (-b) (Pi.single i 1))) = 0 := by
        rw [wGrad_shiftVec_dot, hrG]; simp [dot3]
      rw [show shiftVec a b (shiftVec (-a) (-b) (Pi.single i 1)) = Pi.single i 1 by
        simpa using shiftVec_inv (-a) (-b) (Pi.single i 1)] at hd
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
    first
      | exact this.resolve_right hr2
      | exact (mul_eq_zero.mp this).resolve_left hr2
      | exact this.resolve_left hr2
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
        simp [dot3, h1, hℓ'2] at hvℓ
        first
          | exact hvℓ.resolve_left h0
          | exact (mul_eq_zero.mp hvℓ).resolve_left h0
      have hvW' : v 1 ^ 2 * v 2 = 0 := by
        simpa [wPoly, hv0, ha3, ha4, ha6] using hvW
      rcases mul_eq_zero.mp hvW' with hy2 | hz
      · left; exact ⟨hv0, pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hy2⟩
      · right; right; exact ⟨h1, hv0, hz⟩
    · let lam := -(ℓ' 0 / ℓ' 1)
      have hv1 : v 1 = lam * v 0 := by
        simp [dot3, hℓ'2] at hvℓ
        apply mul_left_cancel₀ h1
        have hl : ℓ' 1 * (lam * v 0) = -(ℓ' 0 * v 0) := by
          dsimp only [lam]
          field_simp
          first | done | ring
        rw [hl]; linear_combination hvℓ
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
        · linear_combination e0
        · linear_combination e1
        · linear_combination e2 - a * e0 - b * e1
      exact funext hlin
    apply hcross'
    rcases hp_c with ⟨h1, hp0, hp1, hpx⟩ | ⟨h1, hp0, hp2⟩ <;>
    rcases hq_c with ⟨_, hq0, hq1, hqx⟩ | ⟨h1', hq0, hq2⟩
    · have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      have hq2 : q' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hqx; exact hq0 hqx
      ext i; fin_cases i <;> simp [cross3, hp1, hq1, hpx, hqx] <;> ring
    · first | exact absurd h1' h1 | exact absurd h1 h1' | simp_all
    · first | exact absurd h1 ‹ℓ' 1 ≠ 0› | exact absurd ‹ℓ' 1 = 0› h1 | simp_all
    · ext i; fin_cases i <;> simp [cross3, hp0, hq0, hp2, hq2]
  · -- Case (b): `ℓ = c • wGrad W p` ⇒ `dot3 (wGrad W' p') ![0, 0, 1] = 0`, contradicting `x³ ≠ 0`!
    have hgz0 : wGrad W' p' 2 = 0 := by
      have h1 : dot3 ℓ' ![0, 0, 1] = 0 := by simp [dot3, hℓ'2]
      have h2 : dot3 ℓ' ![0, 0, 1] = dot3 ℓ (shiftVec (-a) (-b) ![0, 0, 1]) := by
        have := hdot_shift (shiftVec (-a) (-b) ![0, 0, 1]); rwa [(show shiftVec a b (shiftVec (-a) (-b) ![0, 0, 1]) = ![0, 0, 1] by simpa using shiftVec_inv (-a) (-b) ![0, 0, 1])] at this
      rw [h2] at h1
      have h3 : dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
        have : c * dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
          have h1c := h1
          simp only [dot3, hℓG] at h1c ⊢
          linear_combination h1c
        exact (mul_eq_zero.mp this).resolve_left hc
      rw [← wGrad_shiftVec_dot W a b p (shiftVec (-a) (-b) ![0, 0, 1]), (show shiftVec a b (shiftVec (-a) (-b) ![0, 0, 1]) = ![0, 0, 1] by simpa using shiftVec_inv (-a) (-b) ![0, 0, 1])] at h3
      simpa [dot3] using h3
    rcases hp_c with ⟨_, hp0, hp1, hpx⟩ | ⟨_, hp0, hp2⟩
    · have : wGrad W' p' 2 = p' 0 ^ 3 / p' 2 := by
        have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
        rw [eq_div_iff hp2]
        simp [wGrad, hp1, ha3, ha4, ha6]
        first
          | linear_combination (-(p' 0 ^ 2)) * hpx
          | linear_combination (p' 0 ^ 2) * hpx
          | linear_combination (-(p' 0 ^ 2) * p' 2) * hpx
          | linear_combination (p' 0 ^ 2 * p' 2) * hpx
      have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      rw [this] at hgz0
      exact div_ne_zero (pow_ne_zero 3 hp0) hp2 hgz0
    · simp [wGrad, hp0, hp2, ha3, ha4, ha6] at hgz0
      have hp1 : p' 1 ≠ 0 := by
        intro h1; apply hp'G; ext i; fin_cases i <;> simp [wGrad, hp0, h1, hp2, ha3, ha4, ha6]
      exact hp1 hgz0

#print axioms Q4aProof.nonsingular_of_line_on_cubic

open scoped WeierstrassCurve.Projective in
/-- Reduction of the addition formula along any ring map, whenever equivalence of the images
reflects equivalence (the chord and doubling cases). Generic in `R`, `S`, `W`, `f`. -/
lemma add_map_of_reflect {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (f : R →+* S) (P Q : Fin 3 → R) (h : (f ∘ P) ≈ (f ∘ Q) → P ≈ Q) :
    f ∘ W.add P Q = (W.map f).add (f ∘ P) (f ∘ Q) := by
  by_cases hK : P ≈ Q
  · have hk : (f ∘ P) ≈ (f ∘ Q) := by
      obtain ⟨u, hu⟩ := hK
      refine ⟨Units.map f.toMonoidHom u, ?_⟩
      rw [← hu]; funext i; simp [Units.smul_def]
    rw [WeierstrassCurve.Projective.add_of_equiv hK, WeierstrassCurve.Projective.add_of_equiv hk,
      WeierstrassCurve.Projective.map_dblXYZ]
  · have hk : ¬ (f ∘ P) ≈ (f ∘ Q) := fun h' => hK (h h')
    rw [WeierstrassCurve.Projective.add_of_not_equiv hK, WeierstrassCurve.Projective.add_of_not_equiv hk,
      WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- The sum representative chosen by equivalence after a ring map `f`: it maps to the sum over the target. -/
lemma add_map_by_equiv {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (f : R →+* S) (P Q : Fin 3 → R) :
    f ∘ (if (f ∘ P) ≈ (f ∘ Q) then W.dblXYZ P else W.addXYZ P Q) = (W.map f).add (f ∘ P) (f ∘ Q) := by
  by_cases h : (f ∘ P) ≈ (f ∘ Q)
  · rw [if_pos h, WeierstrassCurve.Projective.add_of_equiv h, WeierstrassCurve.Projective.map_dblXYZ]
  · rw [if_neg h, WeierstrassCurve.Projective.add_of_not_equiv h, WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- The same representative pushed along a second ring map `g`, when `g` sees the same equivalence as `f`. -/
lemma add_map_by_equiv_second {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (W : WeierstrassCurve.Projective R) (f : R →+* S) (g : R →+* T) (P Q : Fin 3 → R)
    (h1 : (f ∘ P) ≈ (f ∘ Q) → (g ∘ P) ≈ (g ∘ Q)) (h2 : ¬ (f ∘ P) ≈ (f ∘ Q) → ¬ (g ∘ P) ≈ (g ∘ Q)) :
    g ∘ (if (f ∘ P) ≈ (f ∘ Q) then W.dblXYZ P else W.addXYZ P Q) = (W.map g).add (g ∘ P) (g ∘ Q) := by
  by_cases h : (f ∘ P) ≈ (f ∘ Q)
  · rw [if_pos h, WeierstrassCurve.Projective.add_of_equiv (h1 h), WeierstrassCurve.Projective.map_dblXYZ]
  · rw [if_neg h, WeierstrassCurve.Projective.add_of_not_equiv (h2 h), WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- Equivalence over the fraction field descends to equivalence over the ring for primitive representatives,
and is then carried by ANY ring map (the residue map included). The scaling unit `u` is the image of
`P j · (Q j)⁻¹`, and `u⁻¹` of `Q i · (P i)⁻¹`; injectivity makes their product 1 in the ring. -/
lemma equiv_map_of_field_equiv {R K T : Type*} [CommRing R] [Field K] [CommRing T]
    (f : R →+* K) (hf : Function.Injective f) (g : R →+* T) (P Q : Fin 3 → R)
    (hP : ∃ i, IsUnit (P i)) (hQ : ∃ j, IsUnit (Q j))
    (h : (f ∘ P) ≈ (f ∘ Q)) : (g ∘ P) ≈ (g ∘ Q) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := hQ
  have hk : ∀ k, (u : K) * f (Q k) = f (P k) := fun k => by
    have := congrFun hu k
    simpa [Units.smul_def] using this
  have hfa : f (P j * ↑(hj.unit⁻¹)) = u := by
    have hQj : f (Q j) * f ↑(hj.unit⁻¹) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
    rw [map_mul, ← hk j, mul_assoc, hQj, mul_one]
  have hfb : f (Q i * ↑(hi.unit⁻¹)) = ((u⁻¹ : Kˣ) : K) := by
    have hPi : f (P i) * f ↑(hi.unit⁻¹) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have hQi : f (Q i) = ((u⁻¹ : Kˣ) : K) * f (P i) := by
      rw [← hk i, ← mul_assoc, Units.inv_mul, one_mul]
    rw [map_mul, hQi, mul_assoc, hPi, mul_one]
  have hab : (P j * ↑(hj.unit⁻¹)) * (Q i * ↑(hi.unit⁻¹)) = 1 :=
    hf (by rw [map_mul, hfa, hfb, map_one, Units.mul_inv])
  have hPQ : ∀ k, P k = (P j * ↑(hj.unit⁻¹)) * Q k := fun k => hf (by rw [map_mul, hfa, hk k])
  refine ⟨Units.map g.toMonoidHom ⟨P j * ↑(hj.unit⁻¹), Q i * ↑(hi.unit⁻¹), hab,
    by rw [mul_comm]; exact hab⟩, ?_⟩
  funext k
  simp [Units.smul_def, hPQ k, map_mul]

/-- A representative whose reduction is a nonsingular point has a unit coordinate (it is primitive). -/
lemma exists_isUnit_of_nonsingular_residue {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve.Projective (IsLocalRing.ResidueField R)) (q : Fin 3 → R)
    (h : W.Nonsingular (fun x => IsLocalRing.residue R (q x))) : ∃ i, IsUnit (q i) := by
  by_contra hall
  push_neg at hall
  have hz : (fun x => IsLocalRing.residue R (q x)) = 0 := by
    funext k
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hall k))
  rw [hz] at h
  simp [WeierstrassCurve.Projective.nonsingular_iff] at h

open scoped WeierstrassCurve.Projective in
/-- Over a field target: when the images are inequivalent the sum is the chord point `addXYZ`, so any
factorisation `addXYZ P Q = d • w` with `f d ≠ 0` gives the sum's class as the class of `f ∘ w`. -/
lemma add_eq_smul_of_not_equiv {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (hf : Function.Injective f) (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0)
    (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) (hdw : W.addXYZ P Q = d • w) :
    (W.map f).add (f ∘ P) (f ∘ Q) ≈ (f ∘ w) := by
  have hfd : f d ≠ 0 := (map_ne_zero_iff f hf).mpr hd
  refine ⟨Units.mk0 (f d) hfd, ?_⟩
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, hdw]
  funext i
  simp [Units.smul_def, map_mul]

/-- Over a discrete valuation ring every nonzero vector is a nonzero scalar times a PRIMITIVE vector:
factor each nonzero coordinate as unit · ϖⁿ and divide by the smallest power. -/
lemma exists_primitive_factor {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (z : Fin 3 → R) (hz : z ≠ 0) :
    ∃ (d : R) (w : Fin 3 → R), d ≠ 0 ∧ (∃ i, IsUnit (w i)) ∧ z = d • w := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hfac : ∀ i, z i ≠ 0 → ∃ (n : ℕ) (u : Rˣ), z i = ↑u * ϖ ^ n := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hϖ
  let S := Finset.univ.filter (fun i => z i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hz
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let n : Fin 3 → ℕ := fun i => if hi : z i ≠ 0 then Classical.choose (hfac i hi) else 0
  let u : Fin 3 → Rˣ := fun i =>
    if hi : z i ≠ 0 then Classical.choose (Classical.choose_spec (hfac i hi)) else 1
  have hnu : ∀ i, z i ≠ 0 → z i = ↑(u i) * ϖ ^ n i := fun i hi => by
    simp only [n, u, dif_pos hi]
    exact Classical.choose_spec (Classical.choose_spec (hfac i hi))
  obtain ⟨i0, hi0S, hmin⟩ := S.exists_min_image n hS
  have hi0 : z i0 ≠ 0 := (Finset.mem_filter.mp hi0S).2
  refine ⟨ϖ ^ n i0, fun i => if z i = 0 then 0 else ↑(u i) * ϖ ^ (n i - n i0),
    pow_ne_zero _ hϖ.ne_zero, ⟨i0, ?_⟩, ?_⟩
  · simp only [if_neg hi0, Nat.sub_self, pow_zero, mul_one]
    exact (u i0).isUnit
  · funext i
    by_cases hi : z i = 0
    · simp [hi]
    · have hle : n i0 ≤ n i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      simp only [Pi.smul_apply, smul_eq_mul, if_neg hi]
      rw [hnu i hi, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]

open scoped WeierstrassCurve.Projective in
/-- The chord point of two nonsingular, inequivalent points (after a map to a field) is not the zero
vector: their sum over the field is nonsingular, and the zero vector never is. -/
lemma addXYZ_ne_zero_of_map {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (P Q : Fin 3 → R) (hP : (W.map f).Nonsingular (f ∘ P))
    (hQ : (W.map f).Nonsingular (f ∘ Q)) (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) : W.addXYZ P Q ≠ 0 := by
  intro h0
  have hn := WeierstrassCurve.Projective.nonsingular_add hP hQ
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, h0] at hn
  have hz : (f ∘ (0 : Fin 3 → R)) = 0 := by funext i; simp
  rw [hz] at hn
  simp [WeierstrassCurve.Projective.nonsingular_iff] at hn

/-- `Nonsingular` in Mathlib's sense is exactly `wPoly = 0` and a nonzero gradient `wGrad`. -/
lemma nonsingular_iff_wGrad {F : Type*} [CommRing F] (W : WeierstrassCurve.Projective F) (P : Fin 3 → F) :
    W.Nonsingular P ↔ wPoly W P = 0 ∧ wGrad W P ≠ 0 := by
  rw [WeierstrassCurve.Projective.nonsingular_iff, WeierstrassCurve.Projective.equation_iff]
  have hg : wGrad W P ≠ 0 ↔ (wGrad W P 0 ≠ 0 ∨ wGrad W P 1 ≠ 0 ∨ wGrad W P 2 ≠ 0) := by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      exact h (funext fun i => by
        fin_cases i
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2)
    · rintro (h | h | h) h0 <;> simp [h0] at h
  rw [hg]
  first
    | rfl
    | (simp only [wPoly, wGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl)
    | simp [wPoly, wGrad]

open scoped WeierstrassCurve.Projective in
/-- A point on the integral cubic reduces onto the reduced cubic. -/
lemma wPoly_map_eq_zero {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (g : R →+* S) (w : Fin 3 → R) (hw : wPoly W w = 0) : wPoly (W.map g) (fun i => g (w i)) = 0 := by
  rw [wPoly_map, hw, map_zero]

open scoped WeierstrassCurve.Projective in
/-- The primitive representative `w` of a nonzero chord sum `addXYZ P Q = d • w` lies on the cubic. -/
lemma wPoly_of_addXYZ_eq_smul {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (W : WeierstrassCurve.Projective R) (f : R →+* K) (hf : Function.Injective f)
    (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0)
    (hP : (W.map f).Nonsingular (f ∘ P)) (hQ : (W.map f).Nonsingular (f ∘ Q))
    (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) (hdw : W.addXYZ P Q = d • w) : wPoly W w = 0 := by
  have hn := WeierstrassCurve.Projective.nonsingular_add hP hQ
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, hdw] at hn
  have h1 := ((nonsingular_iff_wGrad _ _).mp hn).1
  have h2 : wPoly (W.map f) (fun i => f ((fun j => d * w j) i)) = 0 := h1
  rw [wPoly_map, wPoly_smul] at h2
  have h3 : d ^ 3 * wPoly W w = 0 := (map_eq_zero_iff f hf).mp h2
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hd)

/-- The third point of the chord lies on the chord: a polynomial identity with no curve equation
(checked by sympy, `rs24/chord_identity.py`: the expansion is identically zero). -/
lemma dot3_cross3_negVec_addXYZ {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R)
    (P Q : Fin 3 → R) : dot3 (cross3 P Q) (negVec W (W.addXYZ P Q)) = 0 := by
  first
    | (simp only [dot3, cross3, negVec, WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addY,
        WeierstrassCurve.Projective.negY, WeierstrassCurve.Projective.addX, WeierstrassCurve.Projective.negAddY,
        WeierstrassCurve.Projective.addZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)
    | (simp [dot3, cross3, negVec, WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addY,
        WeierstrassCurve.Projective.negY, WeierstrassCurve.Projective.addX, WeierstrassCurve.Projective.negAddY,
        WeierstrassCurve.Projective.addZ]; ring)

/-- Over a domain, the primitive representative `w` of `addXYZ P Q = d • w` has its negation on the chord. -/
lemma dot3_chord_primitive {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Projective R)
    (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0) (hdw : W.addXYZ P Q = d • w) :
    dot3 (cross3 P Q) (negVec W w) = 0 := by
  have h := dot3_cross3_negVec_addXYZ W P Q
  rw [hdw] at h
  have h2 : dot3 (cross3 P Q) (negVec W (d • w)) = d * dot3 (cross3 P Q) (negVec W w) := by
    simp only [dot3, negVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h2] at h
  exact (mul_eq_zero.mp h).resolve_left hd

open scoped WeierstrassCurve.Projective in
/-- Tangent case of VII.2.1 over the residue field: two smooth points `p ≈ q`, and a point `s` on the
cubic whose negation lies on the tangent at `p`; then `s` is smooth. -/
lemma nonsingular_third_of_tangent {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    {p q s : Fin 3 → k} (hp : W.Nonsingular p) (hq : W.Nonsingular q) (hpq : p ≈ q)
    (hsW : wPoly W s = 0) (hs0 : s ≠ 0)
    (hst : dot3 (wGrad W p) (negVec W s) = 0) : W.Nonsingular s := by
  rw [nonsingular_iff_wGrad] at hp hq ⊢
  refine ⟨hsW, ?_⟩
  have hn0 : negVec W s ≠ 0 := by
    intro h
    apply hs0
    have h0 : s 0 = 0 := by simpa [negVec] using congrFun h 0
    have h2 : s 2 = 0 := by simpa [negVec] using congrFun h 2
    have h1 : s 1 = 0 := by simpa [negVec, h0, h2] using congrFun h 1
    funext i
    fin_cases i <;> first | assumption | simp [h0, h1, h2] | simp_all
  have he : dot3 (wGrad W p) p = 0 := by rw [euler_wPoly, hp.1, mul_zero]
  have hqt : dot3 (wGrad W p) q = 0 := by
    obtain ⟨u, hu⟩ := hpq
    have h1 : dot3 (wGrad W p) (u • q) = (u : k) * dot3 (wGrad W p) q := by
      simp only [dot3, Pi.smul_apply, Units.smul_def, smul_eq_mul]; ring
    have hu' : u • q = p := hu
    rw [hu', he] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left u.ne_zero
  have h := nonsingular_of_line_on_cubic W hp.2 hp.1 hp.2 hq.1 hq.2
    (by rw [wPoly_negVec]; exact hsW) hn0 he hqt hst
    (Or.inr ⟨1, one_ne_zero, fun i => (one_mul _).symm⟩)
  have h' := wGrad_negVec_ne_zero W _ h
  rwa [negVec_negVec] at h'

end Alg

/-! ### Section 2: DVR topology helpers (using only compactness + finite residue field) -/

section DVR
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- Principal ideal `π^m R` as a set. -/
def piPow (π : R) (m : ℕ) : Set R := {x | ∃ y, x = π ^ m * y}

lemma piPow_eq_range (π : R) (m : ℕ) : piPow π m = Set.range fun y : R => π ^ m * y := by
  ext x; simp [piPow, eq_comm]

lemma piPow_mem_iff {π : R} (m : ℕ) (x : R) :
    x ∈ piPow π m ↔ x ∈ Ideal.span ({π ^ m} : Set R) := by
  simp only [piPow, Set.mem_setOf_eq, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

lemma isClosed_piPow (π : R) (m : ℕ) : IsClosed (piPow π m) := by
  rw [piPow_eq_range]; exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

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
    ext x; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
    · rintro ⟨y, hy⟩; exact ⟨π ^ m * y, ⟨y, rfl⟩, by linear_combination -hy⟩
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
      exact ⟨w + y, by linear_combination hy + hw⟩
    · rintro ⟨r, ⟨_, hrp⟩, y, rfl⟩ hx
      apply hrp
      obtain ⟨w, hw⟩ := hx
      exact ⟨w - y, by linear_combination hw⟩
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun r _ =>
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
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [continuous_discrete_rng]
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
  have hg : g = e.symm ∘ fun x => ⟨f x, ⟨g x, hfg x⟩⟩ := by
    ext x
    exact hbij.1 (show φ (g x) = φ (e.symm ⟨f x, ⟨g x, hfg x⟩⟩) by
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
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      refine ⟨(u : R) * π ^ (deg i - m), ?_⟩
      rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hle]
  have hndiv0 : F x₀ i₀ ∉ piPow π (m + 1) := by
    have hi₀ : F x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    rintro ⟨y, hy⟩
    have : (u : R) = π * y := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [show π ^ m * (u : R) = F x₀ i₀ by rw [hu, mul_comm, hdeg0], hy, pow_succ, mul_assoc]
    exact (isUnit_iff_not_mem_piPow_one hπ (u : R)).mp u.isUnit ⟨y, by rw [pow_one]; exact this⟩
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
      dsimp only at hy
      exact ⟨y, by linear_combination -hy⟩
    obtain ⟨a, ha⟩ := hdiv0 i
    obtain ⟨b, hb⟩ := hxi
    exact ⟨a + π * b, by rw [pow_succ] at hb; linear_combination ha + hb⟩
  -- Choose `g` via divisibility on `U` (and `0` outside `U`).
  let g : X → Fin 3 → R := fun x i =>
    if hx : x ∈ U then (hmemU x hx i).choose else 0
  have hfg : ∀ x ∈ U, ∀ i, F x i = π ^ m * g x i := fun x hx i => by
    simp only [g, dif_pos hx]
    exact (hmemU x hx i).choose_spec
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
    dsimp only at hy
    linear_combination h1 + hy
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
    field_simp [hb]; exact hab
  let B : R := ∏ i : Fin 3, (hfrac i).choose_spec.choose
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hfrac i).choose_spec.choose_spec.1
  have hBK : algebraMap R K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hB
  have hint : ∀ i, ∃ r : R, algebraMap R K r = algebraMap R K B * p i := fun i => by
    obtain ⟨hb0, hpi⟩ := (hfrac i).choose_spec.choose_spec
    obtain ⟨d, hd⟩ : (hfrac i).choose_spec.choose ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hb : algebraMap R K (hfrac i).choose_spec.choose ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    have hpb : p i * algebraMap R K (hfrac i).choose_spec.choose = algebraMap R K (hfrac i).choose := by
      rw [eq_div_iff hb] at hpi; exact hpi
    refine ⟨(hfrac i).choose * d, ?_⟩
    rw [map_mul, hd, map_mul]
    linear_combination (-(algebraMap R K d)) * hpb
  let r : Fin 3 → R := fun i => (hint i).choose
  have hr : r ≠ 0 := by
    intro h0; apply hp; ext i
    have := (hint i).choose_spec
    have h0i : (hint i).choose = 0 := congrFun h0 i
    rw [h0i, map_zero] at this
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
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      exact ⟨(u : R) * π ^ (deg i - m), by
        rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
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
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [← (hdiv i₀).choose_spec, hu, mul_comm, hdeg0]
    rw [hq0]; exact u.isUnit
  · intro i
    simp only [Units.val_mk0]
    field_simp [hπK]
    have h1 := (hint i).choose_spec
    have hri : (hint i).choose = π ^ m * q i := (hdiv i).choose_spec
    rw [hri, map_mul] at h1
    linear_combination h1

end DVR

/-! ### Section 3: Projective curve topology (both `S_K` and `S_𝒪`) -/

-- copied from the parent RS55a L2090 (kernel-accepted there)
open scoped WeierstrassCurve.Projective in
lemma equiv_of_cross3_eq_zero {K : Type*} [Field K] {p q : Fin 3 → K} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : cross3 p q = 0) : p ≈ q := by
  have h0 : p 1 * q 2 - p 2 * q 1 = 0 := by simpa [cross3] using congrFun h 0
  have h1 : p 2 * q 0 - p 0 * q 2 = 0 := by simpa [cross3] using congrFun h 1
  have h2 : p 0 * q 1 - p 1 * q 0 = 0 := by simpa [cross3] using congrFun h 2
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hq (funext hc)
  have key : ∀ j, p j * q i = p i * q j := by
    intro j
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
      first | ring | linear_combination h0 | linear_combination (-1 : K) * h0 | linear_combination h1 |
        linear_combination (-1 : K) * h1 | linear_combination h2 | linear_combination (-1 : K) * h2
  have hpi : p i ≠ 0 := by
    intro hpi0
    apply hp
    funext j
    have hj := key j
    rw [hpi0, zero_mul] at hj
    simpa [hi] using hj
  refine ⟨Units.mk0 (p i / q i) (div_ne_zero hpi hi), ?_⟩
  show Units.mk0 (p i / q i) (div_ne_zero hpi hi) • q = p
  funext j
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  field_simp
  first | linear_combination key j | linear_combination (-1 : K) * key j


section TopCurve
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- A nonsingular projective solution is not the zero vector (every partial vanishes at 0). -/
lemma ne_zero_of_nonsingular {k : Type*} [Field k] {W : WeierstrassCurve.Projective k} {p : Fin 3 → k}
    (h : W.Nonsingular p) : p ≠ 0 := by
  rintro rfl
  rw [WeierstrassCurve.Projective.nonsingular_iff] at h
  simp at h

/-- For an elliptic Weierstrass curve over a field, every nonzero solution is nonsingular. -/
lemma nonsingular_of_wPoly_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    [W.IsElliptic] {p : Fin 3 → k} (hp : p ≠ 0) (heq : wPoly W p = 0) :
    W.Nonsingular p := by
  -- Bridges `wPoly` to Mathlib's `Projective.Nonsingular` for elliptic curves (12-21: replaces the invented
  -- `polynomial_ne_zero_of_isElliptic`): split on Z; Z = 0 forces X = 0, Y ≠ 0; Z ≠ 0 is the affine statement.
  have hE : W.Equation p := by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using heq
  by_cases hz : p 2 = 0
  · have hx : p 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero hE hz
    have hy : p 1 ≠ 0 := by
      intro hy; apply hp; ext i; fin_cases i <;> simp [hx, hy, hz]
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    exact ⟨hE, Or.inr (by simp [hx, hy])⟩
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp hE)

/-- Nonzero solutions of `W` over `K`. -/
abbrev SK (W : WeierstrassCurve.Projective K) := {p : Fin 3 → K // p ≠ 0 ∧ wPoly W p = 0}

/-- Primitive solutions of `W₀` over `R`. -/
abbrev SR (W₀ : WeierstrassCurve.Projective R) :=
  {p : Fin 3 → R // (∃ i, IsUnit (p i)) ∧ wPoly W₀ p = 0}

def toPtK (W : WeierstrassCurve.Projective K) [W.IsElliptic] (p : SK W) : W.Point :=
  { point := ⟦p.1⟧, nonsingular := nonsingular_of_wPoly_zero W p.2.1 p.2.2 }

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
    intro h0; exact (ne_zero_of_nonsingular hns) h0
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
  exact ⟨c, funext fun i => (hq i).symm⟩

lemma toPtR_eq_iff (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (s₁ s₂ : SR W₀) :
    toPtR (K := K) W₀ s₁ = toPtR (K := K) W₀ s₂ ↔
      ∃ u : Rˣ, ∀ i, s₂.1 i = (u : R) * s₁.1 i := by
  constructor
  · intro h
    have hpt : (⟦fun i => algebraMap R K (s₁.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
        ⟦fun i => algebraMap R K (s₂.1 i)⟧ := congrArg WeierstrassCurve.Projective.Point.point h
    obtain ⟨c, hc⟩ := Quotient.exact hpt.symm
    obtain ⟨i₁, hi₁⟩ := s₁.2.1
    obtain ⟨i₂, hi₂⟩ := s₂.2.1
    let a : R := s₂.1 i₁ * (hi₁.unit⁻¹ : Rˣ)
    let b : R := s₁.1 i₂ * (hi₂.unit⁻¹ : Rˣ)
    have h1 : algebraMap R K a = c := by
      have hc1 : (c : K) * algebraMap R K (s₁.1 i₁) = algebraMap R K (s₂.1 i₁) :=
        congrFun hc i₁
      have hne1 : algebraMap R K (s₁.1 i₁) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₁.unit).ne_zero
      change algebraMap R K (s₂.1 i₁ * ↑hi₁.unit⁻¹) = c
      rw [map_mul, ← hc1]
      field_simp [hne1]
      simp [map_units_inv]
      exact mul_inv_cancel₀ hne1
    have h2 : algebraMap R K b = (c : K)⁻¹ := by
      have hc2 : (c : K) * algebraMap R K (s₁.1 i₂) = algebraMap R K (s₂.1 i₂) :=
        congrFun hc i₂
      have hne2 : algebraMap R K (s₂.1 i₂) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₂.unit).ne_zero
      change algebraMap R K (s₁.1 i₂ * ↑hi₂.unit⁻¹) = (c : K)⁻¹
      have hu2 : algebraMap R K (↑hi₂.unit⁻¹ : R) = (algebraMap R K (s₂.1 i₂))⁻¹ := by
        simp [map_units_inv]
      have hne1' : algebraMap R K (s₁.1 i₂) ≠ 0 := by
        intro h0; apply hne2; rw [← hc2, h0, mul_zero]
      rw [map_mul, hu2, ← hc2]
      field_simp [c.ne_zero, hne1']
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
    symm
    apply Quotient.sound
    refine ⟨Units.map (algebraMap R K).toMonoidHom u, funext fun i => ?_⟩
    simp [hu i, map_mul, Units.smul_def]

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
  refine isClosed_coinduced.mpr ?_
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
  symm
  apply le_antisymm
  · -- `projTop ≤ intTop`: `toPtK W` is continuous into `intTop` via local rescaling.
    refine continuous_iff_coinduced_le.mp ?_
    letI := intTop (K := K) W₀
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
      have h1 := hF_spec p.1 i
      rw [hfg p.1 p.2 i, map_mul] at h1
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      show algebraMap R K (π ^ m) / algebraMap R K (π ^ M) * algebraMap R K (g p.1 i) = _
      rw [div_mul_eq_mul_div, div_eq_iff hπM]
      linear_combination h1
    have hcont_on : @ContinuousOn (SK W) W.Point _ (intTop (K := K) W₀) (toPtK W) U' := by
      letI := intTop (K := K) W₀
      let e : U' ≃ₜ U :=
        { toFun := fun p => ⟨⟨p.1, let ⟨q, _, hq⟩ := p.2; hq ▸ q.2⟩,
            by obtain ⟨q, hqU, hq⟩ := p.2; convert hqU using 1; exact Subtype.ext (by first | exact hq.symm | exact hq)⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            first
              | (apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val)
              | fun_prop
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      rw [continuousOn_iff_continuous_restrict]
      have : U'.domRestrict (toPtK W) = (toPtR (K := K) W₀ ∘ gSR) ∘ e :=
        funext fun p => hagree (e p)
      rw [this]
      exact (continuous_coinduced_rng.comp hgSR_cont).comp e.continuous
    exact @ContinuousOn.continuousAt _ _ _ (intTop (K := K) W₀) _ _ _ hcont_on (hU'.mem_nhds hp₀U')
  · -- `intTop ≤ projTop`: `toPtR = toPtK ∘ incl` is continuous into `projTop`.
    refine continuous_iff_coinduced_le.mp ?_
    have hincl : Continuous (fun s : SR W₀ =>
        (⟨fun i => algebraMap R K (s.1 i),
          by
            obtain ⟨i, hi⟩ := s.2.1
            intro h0
            exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero (congrFun h0 i),
          by rw [wPoly_map, s.2.2, map_zero]⟩ : SK W)) :=
      (continuous_pi fun i => hemb.continuous.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    exact @Continuous.comp _ _ _ _ _ (projTop W) _ _ continuous_coinduced_rng hincl

/-- A linear shift `shiftVec r t` is a homeomorphism for `projTop`. -/
lemma continuous_shiftPts (W : WeierstrassCurve.Projective K) [W.IsElliptic] (r t : K)
    [(shiftW W r t).IsElliptic] :
    @Continuous W.Point (shiftW W r t).Point (projTop W) (projTop (shiftW W r t))
      (fun P => { point := ⟦shiftVec r t (Quotient.out P.point)⟧, nonsingular := (by
        have hns := P.nonsingular; rw [← Quotient.out_eq P.point] at hns
        have h0 : shiftVec r t (Quotient.out P.point) ≠ 0 := by
          intro h; apply (ne_zero_of_nonsingular hns)
          all_goals (refine (shiftVec_inv r t (Quotient.out P.point)).symm.trans ?_
                     rw [h]; first | done | (ext i; fin_cases i <;> simp [shiftVec]))
        exact nonsingular_of_wPoly_zero _ h0 (by
          rw [wPoly_shiftVec]
          simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1)) }) := by
  letI := projTop W
  letI := projTop (shiftW W r t)
  refine continuous_coinduced_dom.mpr ?_
  let f : SK W → SK (shiftW W r t) := fun p =>
    ⟨shiftVec r t p.1,
     fun h => p.2.1 (by rw [← shiftVec_inv r t p.1, h]; ext i; fin_cases i <;> simp [shiftVec]),
     by rw [wPoly_shiftVec, p.2.2]⟩
  have hc : ∀ j : Fin 3, Continuous fun p : SK W => p.1 j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  have hf : Continuous f :=
    (continuous_pi fun i => by
      fin_cases i <;> simp [f, shiftVec] <;>
        first
          | exact (hc 0).sub (continuous_const.mul (hc 2))
          | exact (hc 1).sub (continuous_const.mul (hc 2))
          | exact hc 2).subtype_mk _
  -- 12-21: congr instead of rewriting with a hand copy of the map (Point's `point` is implicit at this pin)
  refine (continuous_coinduced_rng.comp hf).congr fun p => ?_
  apply WeierstrassCurve.Projective.Point.ext
  obtain ⟨c, hc'⟩ := Quotient.exact (Quotient.out_eq (toPtK W p).point)
  symm
  apply Quotient.sound
  refine ⟨c, funext fun i => ?_⟩
  have := fun j => congrFun hc' j
  fin_cases i <;> simp [f, shiftVec, Units.smul_def, ← this 0, ← this 1, ← this 2] <;> ring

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
    have heq : U.domRestrict f = toPtK W ∘ FU :=
      funext fun x => WeierstrassCurve.Projective.Point.ext (hagree x.1 x.2)
    rw [heq]
    exact continuous_coinduced_rng.comp hFU
  exact hco.continuousAt (hU.mem_nhds hx₀)


/-- E0 (points with nonsingular reduction) is open for `intTop` (Obligation Master 12-21: the piece `Q4a_E0_open`, which no
file had). Its preimage in `SR` is `{s | reduction of s nonsingular}`: a nonsingular reduction makes any representative
primitive, `toPtR_eq_iff` makes it a unit multiple of `s`, and nonsingularity is invariant under unit scaling. That set is
the preimage of a set in the discrete space `Fin 3 → k` under the continuous map `s ↦ residue ∘ s`. -/
lemma isOpen_E0_intTop {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R)
    [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsOpen (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀)
      {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [intTop, isOpen_coinduced]
  have hwe : ∀ (W : WeierstrassCurve.Projective K) (p : Fin 3 → K), W.Equation p ↔ wPoly W p = 0 := by
    intro W p; rw [WeierstrassCurve.Projective.equation_iff]; rfl
  have hset : (toPtR (K := K) W₀) ⁻¹' {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} =
      (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) ⁻¹'
        {x | (W₀.map (IsLocalRing.residue R)).Nonsingular x} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, hns⟩
      have hq0 : (fun i => IsLocalRing.residue R (q i)) ≠ 0 := ne_zero_of_nonsingular hns
      obtain ⟨i, hi⟩ : ∃ i, IsLocalRing.residue R (q i) ≠ 0 := by
        by_contra h; push_neg at h; exact hq0 (funext h)
      have hunit : IsUnit (q i) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
      have hpt : (⟦fun i => algebraMap R K (s.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
          ⟦fun i => algebraMap R K (q i)⟧ := hq
      have hsK : (W₀.map (algebraMap R K)).Equation (fun i => algebraMap R K (s.1 i)) := by
        rw [hwe, wPoly_map, s.2.2, map_zero]
      have hqK := (WeierstrassCurve.Projective.equation_of_equiv (Quotient.exact hpt)).mp hsK
      have hqW : wPoly W₀ q = 0 := by
        apply IsFractionRing.injective R K
        rw [map_zero, ← wPoly_map, ← hwe]; exact hqK
      let sq : SR W₀ := ⟨q, ⟨i, hunit⟩, hqW⟩
      have heq : toPtR (K := K) W₀ s = toPtR (K := K) W₀ sq := WeierstrassCurve.Projective.Point.ext hpt
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s sq).mp heq
      have hsc : (fun j => IsLocalRing.residue R (q j)) =
          (IsLocalRing.residue R (u : R)) • (fun j => IsLocalRing.residue R (s.1 j)) :=
        funext fun j => by simp [show q j = (u : R) * s.1 j from hu j, map_mul]
      rw [hsc] at hns
      exact (WeierstrassCurve.Projective.nonsingular_smul _ (u.isUnit.map (IsLocalRing.residue R))).mp hns
    · intro hs; exact ⟨s.1, rfl, hs⟩
  have hcont : Continuous (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) :=
    continuous_pi fun i => (continuous_residue hπ).comp ((continuous_apply i).comp continuous_subtype_val)
  rw [hset]
  exact hcont.isOpen_preimage _ (isOpen_discrete _)

/-- Translation by `R` is continuous at every point other than `R`: one `addXYZ` formula, nonvanishing near `P₀`
(via `continuousAt_toPtK_of_formula` on `SK W`, the open set `cross3 · r ≠ 0`, `add_of_not_equiv`, `nonsingular_add`).
Named hole (Obligation Master route 12-21); everything below it is checked. -/
lemma toPtK_surjective (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    Function.Surjective (toPtK W) := fun P => by
  have hns : W.Nonsingular (Quotient.out P.point) := by
    have := P.nonsingular; rwa [← Quotient.out_eq P.point] at this
  have hwe : W.Equation (Quotient.out P.point) := hns.1
  refine ⟨⟨Quotient.out P.point, ne_zero_of_nonsingular hns, ?_⟩, ?_⟩
  · rw [WeierstrassCurve.Projective.equation_iff] at hwe; exact hwe
  · exact WeierstrassCurve.Projective.Point.ext (Quotient.out_eq P.point)

open scoped WeierstrassCurve.Projective in
lemma continuousAt_add_right_of_ne (W : WeierstrassCurve.Projective K) [W.IsElliptic] (R P₀ : W.Point)
    (h : P₀ ≠ R) : @ContinuousAt W.Point W.Point (projTop W) (projTop W) (fun P => P + R) P₀ := by
  letI := projTop W
  obtain ⟨r, rfl⟩ := toPtK_surjective W R
  have hwp : ∀ p : Fin 3 → K, wPoly W p = 0 ↔ W.Equation p := fun p => by
    rw [WeierstrassCurve.Projective.equation_iff]; rfl
  -- toPtK s = toPtK r  <->  cross3 s r = 0
  have heqv : ∀ s : SK W, toPtK W s = toPtK W r ↔ cross3 s.1 r.1 = 0 := fun s => by
    constructor
    · intro hs
      have hpt : (⟦s.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦r.1⟧ :=
        congrArg WeierstrassCurve.Projective.Point.point hs
      obtain ⟨c, hc⟩ := Quotient.exact hpt
      rw [← hc]; ext i; fin_cases i <;> simp [cross3, Units.smul_def] <;> ring
    · intro h0
      exact WeierstrassCurve.Projective.Point.ext (Quotient.sound (equiv_of_cross3_eq_zero s.2.1 r.2.1 h0))
  -- V = {P | P ≠ toPtK r} is open
  have hV : IsOpen {P : W.Point | P ≠ toPtK W r} := by
    have hc : IsClosed {P : W.Point | P = toPtK W r} := by
      refine isClosed_coinduced.mpr ?_
      have : toPtK W ⁻¹' {P | P = toPtK W r} = (fun s : SK W => cross3 s.1 r.1) ⁻¹' {0} := by
        ext s; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]; exact heqv s
      rw [this]
      refine isClosed_singleton.preimage ?_
      have hpoly : Continuous fun p : Fin 3 → K => cross3 p r.1 :=
        continuous_pi fun i => by fin_cases i <;> simp [cross3] <;> fun_prop
      exact hpoly.comp continuous_subtype_val
    exact hc.isOpen_compl
  -- on V, translation is toPtK of the addXYZ formula
  have hq : Topology.IsQuotientMap (toPtK W) := { surjective := toPtK_surjective W, eq_coinduced := rfl }
  have hq' := hq.restrictPreimage_isOpen hV
  have hcontOn : ContinuousOn (fun P : W.Point => P + toPtK W r) {P | P ≠ toPtK W r} := by
    rw [continuousOn_iff_continuous_restrict, hq'.continuous_iff]
    let F : (toPtK W ⁻¹' {P | P ≠ toPtK W r}) → SK W := fun s =>
      ⟨W.addXYZ s.1.1 r.1, by
        have hns := WeierstrassCurve.Projective.nonsingular_add
          (nonsingular_of_wPoly_zero W s.1.2.1 s.1.2.2) (nonsingular_of_wPoly_zero W r.2.1 r.2.2)
        have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
        rw [WeierstrassCurve.Projective.add_of_not_equiv hne] at hns
        exact ⟨ne_zero_of_nonsingular hns, (hwp _).mpr hns.1⟩⟩
    have hpoly : Continuous fun p : Fin 3 → K => W.addXYZ p r.1 :=
      continuous_pi fun i => by
        fin_cases i <;> simp [WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addX,
          WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.addZ,
          WeierstrassCurve.Projective.negAddY, WeierstrassCurve.Projective.negY] <;> fun_prop
    have hF : Continuous F :=
      (hpoly.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    refine (continuous_coinduced_rng.comp hF).congr fun s => ?_
    apply WeierstrassCurve.Projective.Point.ext
    have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
    show (⟦W.addXYZ s.1.1 r.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦W.add s.1.1 r.1⟧
    rw [WeierstrassCurve.Projective.add_of_not_equiv hne]
  exact hcontOn.continuousAt (hV.mem_nhds h)

/-- Translation by `Q` is continuous everywhere WITHOUT a second addition law: away from `Q` use `addXYZ(·, Q)`; at
`P₀ = Q` factor `τ_Q = τ_{Q-R} ∘ τ_R` through any `R ≠ Q` with `Q + R ≠ Q - R`, so both factors are evaluated off their
diagonals. Such an `R` exists unless `E(K_v)` has at most 5 points, where the quotient is finite outright. -/
lemma continuous_add_right_of_aux (W : WeierstrassCurve.Projective K) [W.IsElliptic] (Q : W.Point)
    (hR : ∃ R : W.Point, R ≠ Q ∧ Q + R ≠ Q - R) :
    @Continuous W.Point W.Point (projTop W) (projTop W) (fun P => P + Q) := by
  letI := projTop W
  rw [continuous_iff_continuousAt]
  intro P₀
  by_cases h : P₀ = Q
  · subst h
    obtain ⟨R, hRQ, h2⟩ := hR
    have hfac : (fun P : W.Point => P + P₀) = (fun P => P + (P₀ - R)) ∘ (fun P => P + R) := by
      funext P; simp only [Function.comp]; abel
    rw [hfac]
    exact ContinuousAt.comp (continuousAt_add_right_of_ne W (P₀ - R) (P₀ + R) h2)
      (continuousAt_add_right_of_ne W R P₀ (Ne.symm hRQ))
  · exact continuousAt_add_right_of_ne W Q P₀ h

end TopCurve

end Q4aProof
end Q4aPaste

#print axioms Q4aProof.isOpen_E0_intTop
#print axioms Q4aProof.intTop_eq_projTop
#print axioms Q4aProof.compactSpace_intTop
#print axioms Q4aProof.t2Space_intTop
#print axioms Q4aProof.continuous_shiftPts
#print axioms Q4aProof.isClosedMap_toPtR
#print axioms Q4aProof.nonsingular_of_wPoly_zero
#print axioms Q4aProof.continuous_add_right_of_aux
