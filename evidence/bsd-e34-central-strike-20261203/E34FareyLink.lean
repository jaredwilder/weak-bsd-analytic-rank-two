import E34GenuineComplexFarey
import Mathlib
namespace E34FareyLink
open E34ManinCertificate E34ComplexPeriod

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- integer 2x2 matrix [[a,b],[c,d]] -/
structure M4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

/-- action on column vectors (p,q) representing the cusp p/q (q=0 is ∞). -/
def act (g:M4) (x:ℤ×ℤ) : ℤ×ℤ := (g.a*x.1 + g.b*x.2, g.c*x.1 + g.d*x.2)

/-- boundary value at the cusp represented by (p,q): Binf at ∞, B(p/q) otherwise. -/
noncomputable def Bh (B:ℚ→ℂ) (Binf:ℂ) (x:ℤ×ℤ) : ℂ :=
  if x.2 = 0 then Binf else B ((x.1:ℚ)/(x.2:ℚ))

/-- Γ0(32) period law: for every det-1 integer matrix with 32 ∣ c,
 B̂(γx) − B̂(γy) = B̂(x) − B̂(y) for all cusps x,y. -/
def PeriodLawNZ (B : ℚ → ℂ) (Binf : ℂ) : Prop :=
  ∀ γ : M4, γ.a * γ.d - γ.b * γ.c = 1 → 32 ∣ γ.c →
    ∀ x y : ℤ × ℤ, x ≠ (0, 0) → y ≠ (0, 0) → Bh B Binf (act γ x) - Bh B Binf (act γ y) = Bh B Binf x - Bh B Binf y

/-- symbol of a matrix g: B̂(g·∞) − B̂(g·0). -/
noncomputable def Mg (B:ℚ→ℂ) (Binf:ℂ) (g:M4) : ℂ := Bh B Binf (g.a,g.c) - Bh B Binf (g.b,g.d)

/-- fixed SL2(Z) representative of each P1(Z/32) vertex (bottom row = projectiveVertices v). -/
def rep : Vertex → M4 := ![
 ⟨1, 0, 0, 1⟩, ⟨-40, -1, 1, 0⟩, ⟨-39, -40, 1, 1⟩, ⟨-19, -39, 1, 2⟩, ⟨-13, -40, 1, 3⟩, ⟨-9, -37, 1, 4⟩, ⟨-7, -36, 1, 5⟩, ⟨-6, -37, 1, 6⟩, ⟨-5, -36, 1, 7⟩, ⟨-4, -33, 1, 8⟩, ⟨-4, -37, 1, 9⟩, ⟨-3, -31, 1, 10⟩, ⟨-3, -34, 1, 11⟩, ⟨-3, -37, 1, 12⟩, ⟨-3, -40, 1, 13⟩, ⟨-2, -29, 1, 14⟩, ⟨-2, -31, 1, 15⟩, ⟨-2, -33, 1, 16⟩, ⟨-2, -35, 1, 17⟩, ⟨-2, -37, 1, 18⟩, ⟨-2, -39, 1, 19⟩, ⟨-1, -21, 1, 20⟩, ⟨-1, -22, 1, 21⟩, ⟨-1, -23, 1, 22⟩, ⟨-1, -24, 1, 23⟩, ⟨-1, -25, 1, 24⟩, ⟨-1, -26, 1, 25⟩, ⟨-1, -27, 1, 26⟩, ⟨-1, -28, 1, 27⟩, ⟨-1, -29, 1, 28⟩, ⟨-1, -30, 1, 29⟩, ⟨-1, -31, 1, 30⟩, ⟨-1, -32, 1, 31⟩, ⟨-39, -20, 2, 1⟩, ⟨-25, -38, 2, 3⟩, ⟨-15, -38, 2, 5⟩, ⟨-11, -39, 2, 7⟩, ⟨-7, -32, 2, 9⟩, ⟨-7, -39, 2, 11⟩, ⟨-5, -33, 2, 13⟩, ⟨-5, -38, 2, 15⟩, ⟨-39, -10, 4, 1⟩, ⟨-37, -28, 4, 3⟩, ⟨-31, -39, 4, 5⟩, ⟨-21, -37, 4, 7⟩, ⟨-39, -5, 8, 1⟩, ⟨-37, -14, 8, 3⟩, ⟨-31, -2, 16, 1⟩
]

theorem rep_det_and_bottom :
  (List.finRange 48).all (fun v => decide ((rep v).a*(rep v).d - (rep v).b*(rep v).c = 1 ∧
     projectiveVertices v = ((rep v).c.toNat, (rep v).d.toNat))) = true := by
  decide +kernel

/-- the Manin symbol of a vertex. -/
noncomputable def Mv (B:ℚ→ℂ) (Binf:ℂ) (v:Vertex) : ℂ := Mg B Binf (rep v)

/-- γ := h·adj(g); checks γ ∈ Γ0(32), det 1, and γ·g = h columnwise. -/
def gam (g h:M4) : M4 :=
  ⟨h.a*g.d - h.b*g.c, -h.a*g.b + h.b*g.a, h.c*g.d - h.d*g.c, -h.c*g.b + h.d*g.a⟩

def check (g h:M4) : Bool :=
  decide (g.a*g.d - g.b*g.c = 1) &&
  decide ((gam g h).a*(gam g h).d - (gam g h).b*(gam g h).c = 1) &&
  decide ((gam g h).c % 32 = 0) &&
  decide (act (gam g h) (g.a,g.c) = (h.a,h.c)) &&
  decide (act (gam g h) (g.b,g.d) = (h.b,h.d))

theorem transfer {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (g h:M4)
    (H:check g h = true) : Mg B Binf h = Mg B Binf g := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := H
  have hx : (g.a,g.c) ≠ ((0:ℤ),(0:ℤ)) := by
    intro h; simp only [Prod.mk.injEq] at h; rw [h.1,h.2] at h0; simp at h0
  have hy : (g.b,g.d) ≠ ((0:ℤ),(0:ℤ)) := by
    intro h; simp only [Prod.mk.injEq] at h; rw [h.1,h.2] at h0; simp at h0
  have := hper (gam g h) h1 (Int.dvd_of_emod_eq_zero h2) (g.a,g.c) (g.b,g.d) hx hy
  rw [h3,h4] at this
  exact this

def Smul (g:M4) : M4 := ⟨g.b, -g.a, g.d, -g.c⟩
def Umul (g:M4) : M4 := ⟨g.b, g.b - g.a, g.d, g.d - g.c⟩
def U2mul (g:M4) : M4 := ⟨g.b - g.a, -g.a, g.d - g.c, -g.c⟩

theorem S_checks : (List.finRange 48).all (fun v => check (Smul (rep v)) (rep (Sidx v))) = true := by
  decide +kernel
theorem U_checks : (List.finRange 48).all (fun v => check (Umul (rep v)) (rep (Uidx v))) = true := by
  decide +kernel
theorem U2_checks : (List.finRange 48).all (fun v => check (U2mul (rep v)) (rep (U2idx v))) = true := by
  decide +kernel

def edgeM (e:FareyEdge) : M4 := ⟨e.a, e.b, e.c, e.d⟩

theorem edge_checks : (List.finRange 136).all (fun a =>
    (FareyPath a).all (fun e => check (rep e.idx) (edgeM e))) = true := by
  decide +kernel

theorem Bh_neg (B:ℚ→ℂ) (Binf:ℂ) (p q:ℤ) : Bh B Binf (-p,-q) = Bh B Binf (p,q) := by
  unfold Bh
  simp only [neg_eq_zero, Int.cast_neg, neg_div_neg_eq]

theorem hS_of_period {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (v:Vertex) :
    Mv B Binf v + Mv B Binf (Sidx v) = 0 := by
  have hc := (List.all_eq_true.mp S_checks) v (List.mem_finRange v)
  unfold Mv
  rw [transfer hper _ _ hc]
  simp only [Mg, Smul, Bh_neg]
  ring

theorem hU_of_period {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (v:Vertex) :
    Mv B Binf v + Mv B Binf (Uidx v) + Mv B Binf (U2idx v) = 0 := by
  have hc := (List.all_eq_true.mp U_checks) v (List.mem_finRange v)
  have hc2 := (List.all_eq_true.mp U2_checks) v (List.mem_finRange v)
  unfold Mv
  rw [transfer hper _ _ hc, transfer hper _ _ hc2]
  simp only [Mg, Umul, U2mul, Bh_neg]
  ring

theorem Bh_cuspEq (B:ℚ→ℂ) (Binf:ℂ) (x y:ℤ×ℤ) (h:cuspEq x y = true) :
    Bh B Binf x = Bh B Binf y := by
  unfold cuspEq at h
  unfold Bh
  by_cases hx : x.2 = 0
  · simp only [hx, if_true, decide_eq_true_eq] at h
    simp [hx, h]
  · simp only [hx, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨hy, hxy⟩ := h
    simp only [hx, hy, if_false]
    congr 1
    have hx' : (x.2:ℚ) ≠ 0 := by exact_mod_cast hx
    have hy' : (y.2:ℚ) ≠ 0 := by exact_mod_cast hy
    rw [div_eq_div_iff hx' hy']
    exact_mod_cast hxy

theorem telescope (B:ℚ→ℂ) (Binf:ℂ) (l:List FareyEdge) : ∀ (pos z:ℤ×ℤ),
    pathWalk pos l = some z →
    (l.map (fun e => Mg B Binf (edgeM e))).sum = Bh B Binf z - Bh B Binf pos := by
  induction l with
  | nil =>
    intro pos z h
    simp only [pathWalk, Option.some.injEq] at h
    subst h
    simp
  | cons e t ih =>
    intro pos z h
    simp only [pathWalk] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hrest := ih (e.a,e.c) z h
    have hb := Bh_cuspEq B Binf pos (e.b,e.d) hc.2
    rw [List.map_cons, List.sum_cons, hrest, hb]
    simp only [Mg, edgeM]
    ring

/-- (2) the Farey sum of the period-law symbol is minus the twisted boundary sum. -/
theorem actualComplexFareyTwistSum_eq_boundary {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) :
    actualComplexFareyTwistSum (Mv B Binf) =
      -∑ a:Fin 136, (quadraticCharacter136 a.val) • (B ((a.val:ℚ)/136) - Binf) := by
  unfold actualComplexFareyTwistSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hchi : quadraticCharacter136 a.val = 0
  · simp [hchi]
  have hv := (List.all_eq_true.mp everyCharacterPathValid) a (List.mem_finRange a)
  have he := (List.all_eq_true.mp edge_checks) a (List.mem_finRange a)
  unfold pathValid at hv
  rw [if_neg hchi] at hv
  cases hw : pathWalk (1,0) (FareyPath a) with
  | none => rw [hw] at hv; simp at hv
  | some z =>
    rw [hw] at hv
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hz1, hz2⟩ := hv
    have hmap : (FareyPath a).map (fun e => Mv B Binf e.idx) =
        (FareyPath a).map (fun e => Mg B Binf (edgeM e)) := by
      apply List.map_congr_left
      intro e hmem
      exact (transfer hper _ _ (List.all_eq_true.mp he e hmem)).symm
    rw [hmap, telescope B Binf _ (1,0) z hw]
    have hinf : Bh B Binf (1,0) = Binf := by simp [Bh]
    have hzv : Bh B Binf z = B ((a.val:ℚ)/136) := by
      unfold Bh
      rw [if_neg hz2]
      congr 1
      have hz2' : (z.2:ℚ) ≠ 0 := by exact_mod_cast hz2
      rw [div_eq_div_iff hz2' (by norm_num)]
      exact_mod_cast hz1
    rw [hinf, hzv, smul_neg]

/-- COROLLARY: for ANY boundary function with the Γ0(32) period law,
 the χ136-twisted boundary sum vanishes. -/
theorem quadraticCharacter136_boundary_sum_vanishes (B:ℚ→ℂ) (Binf:ℂ) (hper:PeriodLawNZ B Binf) :
    ∑ a:Fin 136, (quadraticCharacter136 a.val) • (B ((a.val:ℚ)/136) - Binf) = 0 := by
  have h0 := true_E34_conductor136_actual_complex_Farey_vanish (Mv B Binf) (hS_of_period hper) (hU_of_period hper)
  rw [actualComplexFareyTwistSum_eq_boundary hper] at h0
  exact neg_eq_zero.mp h0

#print axioms rep_det_and_bottom
#print axioms quadraticCharacter136_boundary_sum_vanishes
end E34FareyLink
