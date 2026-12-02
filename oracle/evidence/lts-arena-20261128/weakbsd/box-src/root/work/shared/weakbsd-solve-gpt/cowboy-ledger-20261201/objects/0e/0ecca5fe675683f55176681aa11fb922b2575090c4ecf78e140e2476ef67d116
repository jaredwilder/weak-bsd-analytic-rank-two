import FormalConjectures.Millennium.BSD
/-! /solve step 2 (/thinkbigger): measure the continuation engine Mathlib already holds at this pin. -/
open Complex
#check @WeakFEPair
#check @WeakFEPair.Λ
#check @WeakFEPair.differentiable_Λ
#check @StrongFEPair
#check @ModularForm.eta
#check @ModularForm.eta_comp_S
#check @ModularForm.eta_neg_inv
#check @ModularFormClass.qExpansion
#check @CuspFormClass.exp_decay_atImInfty
#check @HurwitzZeta.completedHurwitzZetaEven
-- close-direction shot: the continuation for ONE curve is the only route to s=1
theorem exists_cont (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L :=
  HasseWeil.exists_hasMeromorphicContinuation E
#print axioms exists_cont
