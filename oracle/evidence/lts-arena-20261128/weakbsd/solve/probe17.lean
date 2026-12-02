import FormalConjectures.Millennium.BSD

/-! /solve step 17 probe: which Mathlib names carry 'finitely many ideals of bounded norm' and
'residue field card = absNorm' at the arena pin. -/

#check @Ideal.finite_setOf_absNorm_le
#check @Ideal.absNorm_apply
#check @Ideal.card_quot
#check @Ideal.absNorm_eq_card
#check @IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
#check @IsLocalRing.ResidueField
#check @IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers
#check @IsDedekindDomain.HeightOneSpectrum.ResidueFieldAdicCompletionIntegers
