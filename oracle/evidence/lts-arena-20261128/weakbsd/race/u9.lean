import FormalConjectures.Millennium.BSD
/-! /solve#2 step 15 (/jspace): probe the Mellin-convergence of f_modif (Λ₀ is entire) so Λ(1) = ∫ f_modif. -/
#check @WeakFEPair.hasMellin_modif
#check @WeakFEPair.mellinConvergent_modif
#check @WeakFEPair.differentiable_Λ₀
#check @WeakFEPair.Λ₀_eq
#check @mellin
#print mellin
#check @MellinConvergent
#check @MeasureTheory.integral_pos_iff_support_of_nonneg_ae
#check @MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
