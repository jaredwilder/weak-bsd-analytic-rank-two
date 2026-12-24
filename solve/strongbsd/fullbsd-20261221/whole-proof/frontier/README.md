# The live frontier, 2026-12-23

[`S5_141g_fullBSD_Q.lean`](S5_141g_fullBSD_Q.lean) is the newest whole proof of the frozen `fullBSD_Q` on line S.
The Frontier Formalizer's judge accepted it against its parent with no error other than its named holes
([kernel log](S5_141g_fullBSD_Q.log)). It owes exactly four statements. The kernel wrote each one out as a standalone
theorem in [`S5_141g_fullBSD_Q.needs.lean`](S5_141g_fullBSD_Q.needs.lean):

| Statement the kernel wrote | Mathematics | Status in the literature |
|---|---|---|
| `need_Q2a_period_anchor_integral` | some $\Gamma_0(N)$ modular symbol of the newform has real part $q\cdot 2\int \omega$, $q\in\mathbb Q$, against the curve's real-period integral: the pullback of the Néron differential along the modular parametrization | published (Manin–Drinfeld, Eichler–Shimura) |
| `need_Q2a_padic_part_bad_primes` | the rational $t$ has the BSD ratio's valuation at the finitely many primes dividing $t$ or the ratio | proved for many primes (Kato, Skinner–Urban and later work) |
| `need_Q2a_gross_zagier_kolyvagin_twist` | the rank-1 twist identity that makes the BSD ratio rational | published (Gross–Zagier, Kolyvagin) |
| `need_Q2a_rank_ge2_rationality` | at rank $\ge 2$, $L^{(r)}(E,1)/r! \in \mathbb Q\,\Omega_E\,\mathrm{Reg}(E)$ | open |

The minimal-discriminant scaling of the period is proved inside the kernel in S5_141g. The anchor therefore asks only
for the modular symbol against the integral $2\int \omega$ itself.

The Formalizer's premise query read every reachable library theorem. `WeierstrassCurve.period` appears in exactly
two of them, and neither connects it to a modular symbol. Its links query finds 21 of the 36 pairs of the anchor's
objects held together by no fact. The anchor is therefore one missing comparison theorem, and the Wilder problem
[`WP-bsd-period-anchor-integral.md`](WP-bsd-period-anchor-integral.md) is the campaign building it.
