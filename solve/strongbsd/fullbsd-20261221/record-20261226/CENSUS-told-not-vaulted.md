# The 12 ledger rows told on the README whose files are not in this tree

From the census of 26 December, after this list was vaulted ([CENSUS-now.txt](CENSUS-now.txt)): 724 strong-BSD win rows, 628 vaulted, 12 told here with no file the census can match, 84 neither. Of the 12:
- 7 name files that are now in [told-files/](told-files): S4_09d/e, S4_13a/b, S4_25a/d, S4_26e/f/g, S5_128a/b/c, S5_130a/b and S5_IFF3a/b, each `.lean` with its log. The census's name matcher reads the shorthand `S4_09d/e_fullBSD_Q.lean` as one name, so it still counts these rows as unvaulted.
- 2 record the merged vault PR #48. They name a PR, not a file.
- 3 cite Formalizer work receipts and in-kernel steps that name no single file.

| Ledger key | Session | Date | Row (first 200 characters) |
|---|---|---|---|
| `solve/strongbsd-s4-real-coefficient-symmetry` | 51cd1dee | 2026-12-23 | WON (kernel): S4_09d/e_fullBSD_Q.lean - inside the frozen theorem the newform's symmetry f(z) = conj f(-conj z) is PROVED from the q-expansion: hasSum_qExpansion (h := 1, strict period from Gamma0/Gam |
| `solve/strongbsd-s4-real-lattice-real-place` | 51cd1dee | 2026-12-23 | CLOSE (kernel): S4_13a/b_fullBSD_Q.lean = 5 errors with the all-rank off-support prime split folded in; the open holes are now only the Gamma1 real-period lattice and rationality at rank 1 and rank >= |
| `solve/strongbsd-s4-eichler-shimura-bridge-typechecks` | 51cd1dee | 2026-12-23 | WON (kernel): S4_25a/d_fullBSD_Q.lean - inside the frozen theorem the whole period-to-forms bridge into OpenAI's Eichler-Shimura isomorphism elaborates end to end at the curve's neat level 4N (Lvl <4N |
| `solve/strongbsd-s4-curve-symbol-through-bridge` | 51cd1dee | 2026-12-23 | CLOSE (kernel): S4_26e/f/g_fullBSD_Q.lean, 6 errors - inside the frozen theorem the curve s own holomorphic symbol hol(liftA f_E q x v) at level 4N goes through ParData.of_symbol with IsSymbol from Ei |
| `solve/strongbsd-s5-lattice-steps-split` | 51cd1dee | 2026-12-23 | CLOSE 12-23 (/solve 5 step 20): the lattice argument at each hyperbolic Gamma1 generator split into its steps in-kernel. Step (3) - conj-stable lattice Z*Omega + Z*omega2 has every real part in Z*(Ome |
| `solve/strongbsd-s5-128-padic-good-primes` | 51cd1dee | 2026-12-23 | CLOSE (kernel, offense_fire 12-23): S5_128a/b/c_fullBSD_Q.lean = 3 named obligations, no other error: the rank-0 per-prime identity v_p(t) = v_p(#Sha prod c_p/#tors^2) is PROVED at every prime not div |
| `solve/strongbsd-s5-130-rationality-proved-from-anchor` | 51cd1dee | 2026-12-23 | REDUCED (kernel, offense_fire judge vs S5_128b, 12-23): S5_130a/b_fullBSD_Q.lean, no broken error: Q2a_rank0_rationality (exists t : Q, Re L(1) = t * Omega) PROVED inside the whole proof: OAI Modulari |
| `solve/strongbsd-s5-iff-forward-won` | 51cd1dee | 2026-12-23 | WON (kernel, 12-23): S5_IFF3a/b_fullBSD_Q.lean - theorem FullBSDQ.fullBSD_Q_of_formula (E : Affine Q) [E.IsElliptic] (hBSDformula : forall L, IsLFunction E L -> L^(r)(1)/r! = (#Sha * prod c_v / #tors^ |
| `strongbsd/wave54-cond54a` | c16e2f73 | 2026-12-23 | CLOSE: Frontier Formalizer wave (offense_wave, arsenal 132 kinds) on COND54a's 4 inputs, 4 lean-worker strikers; collect: 0 PROVED, 4 reduced. Real reductions: rank one -> Heegner form (exists non-tor |
| `solve/strongbsd-swhc1-wave3` | 51cd1dee | 2026-12-24 | CLOSE: 12-24 Formalizer wave 3 on SWHC1 (owes 3), collect receipt oracle/frontier_formalizer/work/offense-front/20261224-swhc1-wave3/collect.log: 0 PROVED, 2 REDUCED, 1 NOT PROVED; head count unchange |
| `vault/strongbsd-ppart-machine-pr48` | c16e2f73 | 2026-12-26 | WON 2026-12-26: vault PR https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/48 (branch vault/strongbsd-ppart-machine-20261226, commit eab3314, base ef0707d) - the p-part machine: solve/str |
| `vault/strongbsd-ppart-machine-merged` | c16e2f73 | 2026-12-26 | WON 2026-12-26: PR #48 merged on Jared's word ('Merge PR 48') as 6d58264, now vault main of jaredwilder/weak-bsd-analytic-rank-two: the p-part machine (lemmas/p-part-machine/: 143 Iwasawa files, 246 s |
