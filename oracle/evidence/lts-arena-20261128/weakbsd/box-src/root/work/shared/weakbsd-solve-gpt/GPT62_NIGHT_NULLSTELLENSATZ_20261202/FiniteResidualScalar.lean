import Mathlib
/-! A small exact GL(2,F3) certificate: any subgroup without the central
scalar -I stabilizes a projective line. The proof checks a 21-element
finite universe, not a purported external group classification. -/
namespace GPT62Null.GL3
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure M2 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  deriving DecidableEq, Fintype
def id : M2 := ⟨1,0,0,1⟩
def negId : M2 := ⟨2,0,0,2⟩
def mul (A B : M2) : M2 :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def det (A : M2) : ZMod 3 := A.a*A.d-A.b*A.c
def pow (A : M2) : ℕ → M2
  | 0 => id
  | n+1 => mul (pow A n) A
def safe (A : M2) : Prop :=
  pow A 1 ≠ negId ∧ pow A 2 ≠ negId ∧ pow A 3 ≠ negId ∧ pow A 4 ≠ negId
instance (A : M2) : Decidable (safe A) := by unfold safe; infer_instance
def allowed (A : M2) : Prop := det A≠0 ∧ safe A
instance (A : M2) : Decidable (allowed A) := by unfold allowed; infer_instance
def pairSafe (A B : M2) : Prop :=
  safe (mul A B) ∧ safe (mul (mul A A) B) ∧ safe (mul A (mul B B))
instance (A B : M2) : Decidable (pairSafe A B) := by unfold pairSafe; infer_instance
def act (A : M2) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (A.a*v.1+A.b*v.2,A.c*v.1+A.d*v.2)
def line : Fin 4 → ZMod 3 × ZMod 3 :=
  ![(1,0),(0,1),(1,1),(1,2)]
def fixes (A : M2) (i : Fin 4) : Prop :=
  (act A (line i)).1*(line i).2=(act A (line i)).2*(line i).1
instance (A : M2) (i : Fin 4) : Decidable (fixes A i) := by unfold fixes; infer_instance

theorem det_mul (A B : M2) : det (mul A B)=det A*det B := by unfold det mul; ring
theorem det_id : det id=1 := by decide
theorem id_fixes (i : Fin 4) : fixes id i := by fin_cases i <;> decide
theorem line_ne_zero (i : Fin 4) : line i≠0 := by fin_cases i <;> decide
theorem fixes_iff (A : M2) (i : Fin 4) :
    fixes A i ↔ ∃ r : ZMod 3, act A (line i)=r • line i := by
  revert A i
  decide +kernel

def entries : Fin 21 → M2 :=
  ![⟨0,1,1,0⟩,
    ⟨0,1,2,2⟩,
    ⟨0,2,1,2⟩,
    ⟨0,2,2,0⟩,
    ⟨1,0,0,1⟩,
    ⟨1,0,0,2⟩,
    ⟨1,0,1,1⟩,
    ⟨1,0,1,2⟩,
    ⟨1,0,2,1⟩,
    ⟨1,0,2,2⟩,
    ⟨1,1,0,1⟩,
    ⟨1,1,0,2⟩,
    ⟨1,2,0,1⟩,
    ⟨1,2,0,2⟩,
    ⟨2,0,0,1⟩,
    ⟨2,0,1,1⟩,
    ⟨2,0,2,1⟩,
    ⟨2,1,0,1⟩,
    ⟨2,1,2,0⟩,
    ⟨2,2,0,1⟩,
    ⟨2,2,1,0⟩]
theorem allowed_covered : ∀ A:M2, allowed A → ∃ j:Fin 21,A=entries j := by decide +kernel
theorem at_most_two : ∀ A:M2, allowed A → A≠id →
    ∃ i j:Fin 4, ∀ l:Fin 4, fixes A l → l=i ∨ l=j := by decide +kernel
theorem triple_cert : ∀ i j k:Fin 21,
    pairSafe (entries i) (entries j) →
    pairSafe (entries i) (entries k) →
    pairSafe (entries j) (entries k) →
    ∃ l:Fin 4, fixes (entries i) l ∧ fixes (entries j) l ∧ fixes (entries k) l := by
  decide +kernel

theorem common_line (A B C:M2) (ha:allowed A) (hb:allowed B) (hc:allowed C)
    (hab:pairSafe A B) (hac:pairSafe A C) (hbc:pairSafe B C) :
    ∃ l:Fin 4, fixes A l ∧ fixes B l ∧ fixes C l := by
  obtain ⟨i,rfl⟩ := allowed_covered A ha
  obtain ⟨j,rfl⟩ := allowed_covered B hb
  obtain ⟨k,rfl⟩ := allowed_covered C hc
  exact triple_cert i j k hab hac hbc

theorem scalar_exists {G : Type*} [Group G] (ρ : G→M2)
    (h1:ρ 1=id) (hm:∀ g h,ρ (g*h)=mul (ρ g) (ρ h))
    (hmoves:∀ i:Fin 4, ∃ g:G, ¬fixes (ρ g) i) :
    ∃ g:G, ρ g=negId := by
  by_contra! h
  have hp (g:G) (n:ℕ) : ρ (g^n)=pow (ρ g) n := by
    induction n with
    | zero => simpa [pow] using h1
    | succ n ih => rw [pow_succ,hm,ih]; rfl
  have hs (g:G) : safe (ρ g) := by
    unfold safe
    exact ⟨by rw [←hp]; exact h _,by rw [←hp]; exact h _,
      by rw [←hp]; exact h _,by rw [←hp]; exact h _⟩
  have hd (g:G) : det (ρ g)≠0 := by
    intro hz
    have hh := congrArg det (hm g g⁻¹)
    rw [mul_inv_cancel,h1,det_id,det_mul,hz,zero_mul] at hh
    exact one_ne_zero hh
  have ha (g:G) : allowed (ρ g) := ⟨hd g,hs g⟩
  have hpair (g q:G) : pairSafe (ρ g) (ρ q) := by
    unfold pairSafe
    exact ⟨by rw [←hm]; exact hs _,by rw [←hm,←hm]; exact hs _,
      by rw [←hm,←hm]; exact hs _⟩
  obtain ⟨g0,hg0⟩ := hmoves 0
  have hg0ne : ρ g0≠id := by intro hh; exact hg0 (hh ▸ id_fixes 0)
  obtain ⟨i,j,hij⟩ := at_most_two (ρ g0) (ha g0) hg0ne
  obtain ⟨g1,hg1⟩ := hmoves i
  obtain ⟨g2,hg2⟩ := hmoves j
  obtain ⟨l,h0,hh1,hh2⟩ := common_line _ _ _ (ha g0) (ha g1) (ha g2)
    (hpair g0 g1) (hpair g0 g2) (hpair g1 g2)
  rcases hij l h0 with e|e
  · exact hg1 (e ▸ hh1)
  · exact hg2 (e ▸ hh2)
#print axioms fixes_iff
#print axioms allowed_covered
#print axioms at_most_two
#print axioms triple_cert
#print axioms scalar_exists
end GPT62Null.GL3
