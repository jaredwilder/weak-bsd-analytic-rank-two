import ActualE2605H1FiniteTail500k
set_option maxRecDepth 20000

theorem true_original_unrestricted_all_curves_weakBSD :
  type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  exact?
#print axioms true_original_unrestricted_all_curves_weakBSD
