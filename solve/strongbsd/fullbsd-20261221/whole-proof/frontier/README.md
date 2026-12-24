# The live frontier

## The main line, 2026-12-24: every open goal is the formula itself

[`OM181f_fullBSD_Q.lean`](OM181f_fullBSD_Q.lean) is the newest whole proof of the frozen `fullBSD_Q` on the main line.
It is 8,701 lines with no `sorry` in the source. Its [kernel log](OM181f_fullBSD_Q.log) reports three errors, and each
one is an unsolved goal the proof names. In all three, $q$ is the BSD ratio, defined in the goal as
$\lvert\text{Ш}\rvert\prod_p c_p/\lvert E(\mathbb Q)_{\mathrm{tors}}\rvert^2$:

| Goal the kernel reports | Where | What it says |
|---|---|---|
| `Q2a_L1_value` | rank 0 | $\mathrm{Re}\,L(E,1)=q\,\Omega_E$: the Birch and Swinnerton-Dyer formula at rank 0 |
| `Q2a_symbolS_value` | rank 0 | $\mathrm{Re}\,\{S\}_f=q\,\Omega_E$: the same formula read on the modular symbol of the curve's newform |
| `Q2a_bsd_posrank_value` | rank $\ge1$ | $L^{(r)}(E,1)/r!=q\,\Omega_E\,\mathrm{Reg}(E)$: the formula at positive rank |

So on this line nothing is open except the formula. Every other step of the frozen theorem is accepted by the kernel
inside the same file.

How the line came down, each step judged by the kernel against its parent (the verdict files are beside the proofs):

| Shot | Open goals | Kernel verdict |
|---|:---:|---|
| [OM179a](OM179a_fullBSD_Q.lean) · [log](OM179a_fullBSD_Q.log) · [verdict](OM179a_fullBSD_Q.verdict.json) | 4 | **Closed, 5 to 4.** Proved: some loop $\delta\in\Gamma_0(N)$ has a modular symbol with nonzero real part. No new goal added |
| [OM180a](OM180a_fullBSD_Q.lean) · [log](OM180a_fullBSD_Q.log) · [verdict](OM180a_fullBSD_Q.verdict.json) | 3 | **Reduced, 4 to 3.** The $p$-adic goals at the bad primes and at the good primes are both derived from one value statement, $\mathrm{Re}\,L(E,1)=q\,\Omega_E$ |
| [OM181f](OM181f_fullBSD_Q.lean) · [log](OM181f_fullBSD_Q.log) · [verdict](OM181f_fullBSD_Q.verdict.json) | 3 | **Reduced.** The period statement now rests on the value itself, so all three open goals are the formula |

Hashes of these twelve files are in [`SHA256SUMS-20261224`](SHA256SUMS-20261224).

## Line S, 2026-12-23: the same distance in the literature's own statements

[`S5_141g_fullBSD_Q.lean`](S5_141g_fullBSD_Q.lean) is the newest vaulted whole proof of the frozen `fullBSD_Q` on line S.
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
