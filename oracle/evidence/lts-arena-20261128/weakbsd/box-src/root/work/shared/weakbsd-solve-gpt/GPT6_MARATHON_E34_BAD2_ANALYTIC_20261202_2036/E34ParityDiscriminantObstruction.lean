import Mathlib
/-! DIRECT BAD2 WALL: abstract arithmetic obstruction to good reduction of
an elliptic curve over a 2-adic DVR. For any integral Weierstrass equation,
if 2 is prime, c4 is even and c6=0, then Δ is even. This is the exact
minimal-model obstruction for E34 after a u=2 change: transformed c4
has v2=2, c6 stays zero, and Δ becomes a unit — impossible.
This lemma is the actual invariant structure, not an arbitrary finite sum. -/
namespace E34Bad2
noncomputable section
set_option maxHeartbeats 1500000

theorem parity_discriminant_core
   {R:Type*} [CommRing R] [IsDomain R]
   (h2:(2:R)≠0)
   (hprime:∀ x:R,(2:R)∣x^2 → (2:R)∣x)
   (W:WeierstrassCurve R) (hc4:(2:R)∣W.c₄) (hc6:W.c₆=0) :
   (2:R)∣W.Δ := by
  obtain ⟨c,hc⟩ := hc4
  have hb2sq : (2:R)∣W.b₂^2 := by
    refine ⟨c+12*W.b₄,?_⟩
    have he:W.b₂^2 = W.c₄+24*W.b₄ := by
      rw [WeierstrassCurve.c₄]
      ring
    rw [he,hc]
    ring
  obtain ⟨b,hb⟩ := hprime W.b₂ hb2sq
  have ha1sq : (2:R)∣W.a₁^2 := by
    refine ⟨b-2*W.a₂,?_⟩
    rw [WeierstrassCurve.b₂] at hb
    linear_combination hb
  obtain ⟨s,hs⟩ := hprime W.a₁ ha1sq
  let B:R := s^2+W.a₂
  let D:R := W.a₄+s*W.a₃
  have hb2 : W.b₂ = 4*B := by
    rw [WeierstrassCurve.b₂,hs]
    dsimp [B]
    ring
  have hb4 : W.b₄ = 2*D := by
    rw [WeierstrassCurve.b₄,hs]
    dsimp [D]
    ring
  let E:R := -4*B^3+18*B*D-13*W.b₆
  have h8nonzero : (8:R)≠0 := by
    have he:(8:R)=(2:R)^3 := by norm_num
    rw [he]
    exact pow_ne_zero 3 h2
  have h8zero : (8:R)*(W.b₆-2*E)=0 := by
    have he : (8:R)*(W.b₆-2*E)= -W.c₆ := by
      rw [WeierstrassCurve.c₆,hb2,hb4]
      dsimp [E]
      ring
    rw [he,hc6]
    ring
  have hb6 : W.b₆ = 2*E := by
    have h := (mul_eq_zero.mp h8zero).resolve_left h8nonzero
    exact sub_eq_zero.mp h
  refine ⟨-8*B^2*W.b₈ - 32*D^3 - 54*E^2 + 72*B*D*E,?_⟩
  rw [WeierstrassCurve.Δ,hb2,hb4,hb6]
  ring

#print axioms parity_discriminant_core
end
end E34Bad2
