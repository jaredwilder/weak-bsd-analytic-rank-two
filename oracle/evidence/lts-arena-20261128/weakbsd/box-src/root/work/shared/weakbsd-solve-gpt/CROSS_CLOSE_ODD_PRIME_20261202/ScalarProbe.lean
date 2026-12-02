import ResidualExact
import ResidualScalar
#check Nat.finite_of_card_ne_zero
#check Nat.finite_of_card_pos
#check Finite.of_not_infinite
#check Nat.card_eq_zero
#check Module.finrank_prod
#check Module.finrank_self
#check Module.finrank_fin_fun
#check Module.finrank_pi
#check LinearEquiv.ofFinrankEq
#check LinearEquiv.map_neg
#check LinearEquiv.map_smul
#check LinearEquiv.map_add
#check MulAction.stabilizer
#check MulAction.ker
#check MulAction.toPermHom
#check DistribMulAction.toAddEquiv
#check Representation.ofDistribMulAction
#check MonoidHom.ker
#check MonoidHom.mem_ker
#check MulAction.toPerm
#check Rat.isSquare_iff
example : ¬ IsSquare (3:ℚ) := by
  rw [Rat.isSquare_iff]
  norm_num
  decide
