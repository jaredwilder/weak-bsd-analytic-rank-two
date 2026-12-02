# Deterministic BSD arithmetic prime-selection strike — 2026-12-02

Pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Ten new Lean modules, 19 named theorems with #print axioms. See REPLAY.full.log for actual replay status. Production sources are defined by MODULES.txt and SHA256SUMS; incomplete probes excluded.

## Main new result
**No assumed Chebotarev:** In any Galois number field extension N/K of degree 9, for EVERY normal subgroup H ≤ Gal(N/K) of order 3, infinitely many arithmetic primes of K have a nonidentity Frobenius of order 3 lying IN THAT SPECIFIED H. Built actual fixed field L=N^H, proved degrees [L:K]=[N:L]=3, selected degree-one primes q of L, inert in N/L via prime-zeta residue divergence and finite high-degree bounds, excluded lower ramification, proved complete splitting of p in L/K, lifted true arithmetic Frobenius from N/L to N/K using residue-degree-one norm equality, and proved membership in H by Galois fixed-field restriction. Theorem: CrossCloseCubic.infinitely_frobenius_in_prescribed_normal_three (NormalThreeSubgroupPrime.lean).

A parallel theorem CrossCloseCubic.infinitely_specified_cubic_character proves a selected nonzero Gal(N/L) -> ZMod3 character value at genuine arithmetic Frobenius of N/K; nontriviality follows from prime group order, not a prime assumption.

## New degree-18 selection
For a tower F<K<N with [K:F]=3 and [N:K]=6, if N/K Galois with Galois quadratic and cubic subextensions L,M over K, and N/F Galois, there are infinitely many prime ideals q of K of relative degree one over F, whose base prime splits completely in K/F and whose arithmetic Frobenius in Gal(N/F) is of order six and fixes K. The actual presence of L,M is a structural hypothesis on the tower, not a given prime or Chebotarev. Theorem CrossCloseCubic.infinitely_degree_eighteen_frobenius (DegreeEighteenPrime.lean).

Theorems use independent peer prime-zeta asymptotic, split-packing, ramification, and degree-one high-degree bounds, with 10 pinned direct peer sources.

## Exact BSD limitation
These unconditional prime-selection theorems remove the arithmetic prime-existence condition only for specified cubic/abelian tower configurations. No kernel theorem yet constructs an appropriate N/K with exactly these hypotheses from actual E2605 rational/Heegner Kummer cocycles, verifies needed local congruence and inert quadratic Heegner conditions, or provides the nonzero normalized Heegner seed and global Selmer reciprocity/rank bound. The analytic first Mellin moment H1(E2605)=0 remains unproved, as does unrestricted weak BSD. Do not equate this special Chebotarev slice to general Chebotarev. No PR submitted.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_CUBIC_CHEBOTAREV_20261202/REPLAY.sh

## Final kernel replay receipt
Job ddde83a55a finished exit0, 10 modules rebuilt, 19 axiom endpoints clean. 10 peer sources pinned plus 10 own sources and shell/env manifest checked. No full transitive dependency rebuild claimed.
