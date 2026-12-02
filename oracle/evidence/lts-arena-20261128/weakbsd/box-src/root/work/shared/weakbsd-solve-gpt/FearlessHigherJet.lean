import FormalConjectures.Millennium.BSD
import Mathlib
namespace FearlessJet
open Filter Set MeasureTheory Asymptotics Complex
open scoped Topology
noncomputable def logJet (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun x => Real.log x • logJet f n x

def Rapid (f : ℝ → ℂ) : Prop :=
  LocallyIntegrableOn f (Ioi 0) ∧
  (∀ a : ℝ, f =O[atTop] (fun x : ℝ => x ^ (-a))) ∧
  ∀ b : ℝ, f =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (-b))

theorem log_rapid (f : ℝ → ℂ) (hf : Rapid f) :
    Rapid (fun t => Real.log t • f t) := by
  refine ⟨?_,?_,?_⟩
  · exact hf.1.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (continuousOn_of_forall_continuousAt fun t ht => Real.continuousAt_log (ne_of_gt ht))
  · intro a
    exact isBigO_rpow_top_log_smul (show a < a+1 by linarith) (hf.2.1 (a+1))
  · intro b
    exact isBigO_rpow_zero_log_smul (show b-1 < b by linarith) (hf.2.2 (b-1))

theorem jet_rapid (f : ℝ → ℂ) (hf : Rapid f) (n : ℕ) : Rapid (logJet f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact log_rapid _ ih

theorem mellin_derivative (f : ℝ → ℂ) (hf : Rapid f) :
    deriv (mellin f) = mellin (logJet f 1) := by
  funext s
  exact (mellin_hasDerivAt_of_isBigO_rpow hf.1 (hf.2.1 (s.re+1))
    (by linarith) (hf.2.2 (s.re-1)) (by linarith)).2.deriv

theorem mellin_all_jets (f : ℝ → ℂ) (hf : Rapid f) (n : ℕ) :
    iteratedDeriv n (mellin f) = mellin (logJet f n) := by
  induction n with
  | zero => simp [logJet]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, mellin_derivative _ (jet_rapid _ hf n)]
    rfl

theorem jet_power (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    logJet f n x = Real.log x ^ n • f x := by
  induction n with
  | zero => simp [logJet]
  | succ n ih => change Real.log x • logJet f n x = _; rw [ih,smul_smul,pow_succ']

theorem mellin_entire (f : ℝ → ℂ) (hf : Rapid f) : Differentiable ℂ (mellin f) :=
  fun s => (mellin_hasDerivAt_of_isBigO_rpow hf.1 (hf.2.1 (s.re+1))
    (by linarith) (hf.2.2 (s.re-1)) (by linarith)).2.differentiableAt

theorem central_jet (f : ℝ → ℂ) (hf : Rapid f) (n : ℕ) :
    iteratedDeriv n (mellin f) 1 = ∫ t in Ioi (0:ℝ), Real.log t ^ n • f t := by
  rw [mellin_all_jets f hf n]
  unfold mellin
  simp only [sub_self, cpow_zero, one_smul, jet_power]

theorem exact_order (f : ℝ → ℂ) (hf : Rapid f) (r : ℕ)
    (hvan : ∀ j < r, (∫ t in Ioi (0:ℝ), Real.log t ^ j • f t) = 0)
    (hne : (∫ t in Ioi (0:ℝ), Real.log t ^ r • f t) ≠ 0) :
    analyticOrderAt (mellin f) 1 = r := by
  have ha := (mellin_entire f hf).analyticAt 1
  apply le_antisymm
  · by_contra! h
    have hh := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp
      (show (↑(r+1):ℕ∞) ≤ analyticOrderAt (mellin f) 1 by rw [Nat.cast_add,Nat.cast_one]; exact ENat.natCast_add_one_le_iff.mpr h)
    exact hne ((central_jet f hf r).symm.trans (hh r (by omega)))
  · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
      (fun j hj => (central_jet f hf j).trans (hvan j hj))

#print axioms log_rapid
#print axioms jet_rapid
#print axioms mellin_derivative
#print axioms mellin_all_jets
#print axioms jet_power
#print axioms mellin_entire
#print axioms central_jet
#print axioms exact_order
end FearlessJet
