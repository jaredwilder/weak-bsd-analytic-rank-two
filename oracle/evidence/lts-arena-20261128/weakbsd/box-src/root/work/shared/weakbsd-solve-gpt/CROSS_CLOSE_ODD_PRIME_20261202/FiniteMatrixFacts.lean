import Mathlib
/-! Tiny, exhaustive kernel-computed GL2(F3) local classification.
No native_decide, external certificate, or enumeration of all subgroups. -/
namespace CrossCloseF3
abbrev V := ZMod 3 × ZMod 3
abbrev M := V × V

def act (A : M) (v : V) : V :=
  (A.1.1*v.1+A.1.2*v.2,A.2.1*v.1+A.2.2*v.2)
def mul (A B : M) : M :=
  ((A.1.1*B.1.1+A.1.2*B.2.1,A.1.1*B.1.2+A.1.2*B.2.2),
    (A.2.1*B.1.1+A.2.2*B.2.1,A.2.1*B.1.2+A.2.2*B.2.2))
def I : M := ((1,0),(0,1))
def negI : M := ((2,0),(0,2))
def pow (A : M) : ℕ → M
  | 0 => I
  | n+1 => mul A (pow A n)
def good (A : M) : Prop := ∀ v : V, v≠0 → act A v≠0
instance (A : M) : Decidable (good A) := inferInstanceAs (Decidable (∀ v : V, v≠0 → act A v≠0))
def bad (A : M) : Prop := pow A 1=negI ∨ pow A 2=negI ∨ pow A 3=negI ∨ pow A 4=negI
instance (A : M) : Decidable (bad A) := inferInstanceAs
  (Decidable (pow A 1=negI ∨ pow A 2=negI ∨ pow A 3=negI ∨ pow A 4=negI))
def stable (A : M) (v : V) : Prop := act A v=v ∨ act A v= -v
instance (A : M) (v : V) : Decidable (stable A v) := inferInstanceAs
  (Decidable (act A v=v ∨ act A v= -v))

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 1024
set_option maxRecDepth 100000

theorem order_classification : ∀ A : M, good A → pow A 2=I ∨ pow A 3=I ∨ bad A := by
  decide +kernel

theorem order3_fixed : ∀ A : M, good A → pow A 3=I →
    ∃ v : V, v≠0 ∧ act A v=v := by
  decide +kernel

theorem order3_selection : ∀ A B : M, good A → good B → A≠I → pow A 3=I →
    ¬bad B → ∀ v : V, v≠0 → act A v=v →
      stable B v ∨ bad (mul A B) ∨ bad (mul (pow A 2) B) := by
  decide +kernel

theorem reflection_line : ∀ A : M, good A → pow A 2=I → A≠I → A≠negI →
    ∃ v : V, v≠0 ∧ act A v=v ∧
      ∀ w : V, act A w=w → w=0 ∨ w=v ∨ w= -v := by
  decide +kernel

theorem mul_act (A B : M) (v : V) : act (mul A B) v=act A (act B v) := by
  rcases A with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases B with ⟨⟨e,f⟩,⟨g,h⟩⟩
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> simp [act,mul] <;> ring

theorem act_inj : ∀ A B : M, (∀ v : V, act A v=act B v) → A=B := by
  intro A B h
  have h1 := h (1,0)
  have h2 := h (0,1)
  rcases A with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases B with ⟨⟨e,f⟩,⟨g,j⟩⟩
  simp [act] at h1 h2
  obtain ⟨rfl,rfl⟩ := h1
  obtain ⟨rfl,rfl⟩ := h2
  rfl

theorem negI_act (v : V) : act negI v= -v := by
  rcases v with ⟨x,y⟩
  have h : (2:ZMod 3) = -1 := by decide
  apply Prod.ext <;> simp [act,negI,h]

#print axioms order_classification
#print axioms order3_fixed
#print axioms order3_selection
#print axioms reflection_line
#print axioms mul_act
#print axioms act_inj
#print axioms negI_act
end CrossCloseF3
