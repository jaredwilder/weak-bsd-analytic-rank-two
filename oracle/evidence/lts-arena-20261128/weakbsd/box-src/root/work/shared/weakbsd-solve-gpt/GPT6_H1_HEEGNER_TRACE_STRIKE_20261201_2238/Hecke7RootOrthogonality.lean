import Hecke7AllCoefficients
import Mathlib.Analysis.Fourier.ZMod
/-!
Exact root-of-unity projector for the full p=7 Hecke trace.
The sum of all seventh roots ζ^bn is 7 iff 7|n, and 0 otherwise.
This is kernel proved using the nontriviality of the primitive
additive character of the composite-compatible ZMod DFT.
-/
namespace GPT6HardTrace
open Complex AddChar
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem hecke7_exact_roots_filter (n:ℕ) :
  (∑ b:ZMod 7, (ZMod.stdAddChar b)^n) =
    if 7 ∣ n then (7:ℂ) else 0 := by
  have hmod : ((n:ℕ):ZMod 7)=0 ↔ 7 ∣ n :=
    ZMod.natCast_eq_zero_iff n 7
  have hshift (b:ZMod 7) :
       (ZMod.stdAddChar.mulShift (n:ZMod 7)) b =
         (ZMod.stdAddChar b)^n := by
    rw [AddChar.mulShift_apply,←map_nsmul_eq_pow]
    congr 1
    simp only [nsmul_eq_mul]
  calc
   (∑ b:ZMod 7, (ZMod.stdAddChar b)^n) =
     ∑ b:ZMod 7, (ZMod.stdAddChar.mulShift (n:ZMod 7)) b := by
       exact Finset.sum_congr rfl (fun b hb=>(hshift b).symm)
   _ = if 7 ∣ n then (7:ℂ) else 0 := by
     split_ifs with h
     · have hz: (n:ZMod 7)=0 := hmod.mpr h
       simp [hz,AddChar.mulShift_apply,ZMod.card]
     · have hz: (n:ZMod 7)≠0 := mt hmod.mp h
       exact AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar 7 hz)

#print axioms hecke7_exact_roots_filter
end GPT6HardTrace
