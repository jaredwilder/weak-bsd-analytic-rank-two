import FormalConjectures.Millennium.BSD

/-! /solve step 17 (/jspace) shot: finitely many height-one primes of bounded absolute norm,
in any ring of integers (Dedekind, free and finite over Z, char 0) - the arithmetic half of the
cofinite hypothesis, stated for every number field at once. -/

open IsDedekindDomain

theorem HeightOneSpectrum.finite_setOf_absNorm_le {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S] [CharZero S] (n : ℕ) :
    {v : HeightOneSpectrum S | Ideal.absNorm v.asIdeal ≤ n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le n).preimage HeightOneSpectrum.asIdeal_injective.injOn
