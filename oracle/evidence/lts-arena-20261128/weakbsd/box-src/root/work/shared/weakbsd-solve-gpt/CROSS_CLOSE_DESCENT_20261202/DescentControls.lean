import DescentRank
namespace CrossCloseControls
open CrossCloseDescent
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
def F := ZMod 3
noncomputable def sample : DescentData (ZMod 3) (ZMod 3) (ZMod 3) Bool where
  S := ⊤
  T := ⊥
  lp := fun _ => LinearMap.id
  lm := fun _ => LinearMap.id
  rp := fun q => if q then -LinearMap.id else LinearMap.id
  rm := fun _ => LinearMap.id
  c := 1
  d := fun _ => 1
  e := fun _ q => if q then -1 else 1
  seed_mem := by simp
  seed_ne := by decide
  first := by simp
  second := by intro p q h; cases q <;> simp
  single_rec := by intro p t ht; simp at ht; simp [ht]
  double_rec := by
    intro p q hp s hs
    cases p <;> cases q <;> simp_all
  select_opposite := by intro t ht hn; simp at ht; contradiction
  select_first := by
    intro s hs hn
    exfalso
    apply hn
    exact Submodule.mem_span_singleton.mpr ⟨s,by simp⟩
  select_second := by
    intro p s hs hn hd
    exact ⟨!p,by cases p <;> decide,by simpa using hn,by simp⟩

theorem positive_control : Nat.card sample.S = 3 := sample.card_same

theorem negative_control (f : Fin 9 → sample.S) : ¬ Function.Injective f := by
  intro hi
  haveI : Finite sample.S := inferInstance
  have h := Nat.card_le_card_of_injective f hi
  rw [positive_control,Nat.card_fin] at h
  omega
#print axioms positive_control
#print axioms negative_control
end CrossCloseControls
