# Obligation Master (session a882bdba): strong BSD over Q, the whole proof down to four named statements

Jared Wilder's frozen theorem, never changed:
`theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`
(statement sha bba90fc249f71e7c; frozen copy `FROZEN_SOLVE8_fullBSD_Q.lean`).

## The headline

**The whole proof of strong BSD over Q now compiles with exactly four kernel errors, and each one is a single named
statement.** Every step around them, including all of my own, is accepted by the Lean kernel on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). That covers:

- **Rank zero:** rationality of L(E,1)/Ω for every curve over Q is proved inside the file.
- **Rank one:** rationality is derived in the kernel from one named identity, the Gross-Zagier-Kolyvagin twist identity.
- **The p-part:** the whole p-adic part of the formula rests on two statements. One is the ℓ-part at good primes; the
  other is the valuation identity at the finitely many primes dividing #tors·∏c_p.

Head: `OM216a_fullBSD_Q.lean` (and its twin `OM216c`, the same four errors), fired on the private build tree:

    bash LC/lc_fire.sh --priv OM216a_fullBSD_Q.lean      # from oracle/evidence/solve-strongbsd-20261221; ~220 s

The kernel's last words on it: `OM216a_fullBSD_Q.lean:6675:228: error: unsolved goals`. All four errors are named holes,
and no error sits inside an attempt (receipt `OM216_lc.out`, log `logs/OM216a_fullBSD_Q.log`).

## How it got there: the honest error count, step by step

In the 31-step `/solve` combo, the honest head went from 7 kernel errors to 3. The `/cowboy` ride then rebuilt it into
4 clean named statements, each one smaller than the walls it replaced. Every row below is a whole-proof file that the
kernel judged:

| File | What the kernel now accepts | Errors / named holes | Ledger key |
|---|---|---|---|
| OM198a | the honest restart after OM197a (OM197a was circular: a hole equal to the theorem's own goal, marked INVALID) | 7 | solve/strongbsd-om198a-honest-head |
| OM199a | rank 1 and rank ≥ 2 merged into one positive-rank rationality statement; the Gram determinant equals the regulator by definition | - | solve/strongbsd-om199a-positive-rank-one-hole |
| OM202a | the rank-0 anchor rebuilt from Manin's period-lattice pieces | - | solve/strongbsd-om202a-anchor-period-lattice |
| OM204d | support split into numerator and denominator | 6 | solve/strongbsd-om204d-support-num-den |
| OM206c / OM207f | every p-part branch follows from global support and valuation identities, in natural valuations | - | solve/strongbsd-om206c-global-support, solve/strongbsd-om207f-pparts-natural |
| OM208c | the p-part reduced to two valuation identities plus support | 3 | solve/strongbsd-om208c-three-errors |
| OM209a | numerator support off torsion derived from the numerator identity | 3 | solve/strongbsd-om209a-support-off-torsion |
| OM210c | **numerator support proved at every prime** (coprimality, the torsion identity, omega) | 3 errors, 7 holes | solve/strongbsd-om210c-numerator-support-closed |
| OM211a | **one valuation identity at every prime**; the off-torsion identity derived from it | 3 errors, 6 holes | solve/strongbsd-om211a-one-valuation-identity |
| OM212a | **denominator support derived from that identity**: the p-part rests on ONE statement | 3 errors, 5 holes | wilder/strongbsd-cowboy-den-support |
| OM213a | that identity split: off #tors·∏c_p it is exactly the ℓ-part v_ℓ(t) = v_ℓ#Sha | 4 errors, 6 holes | wilder/strongbsd-cowboy-ell-part-split |
| OM214a | the rank-0 lattice trio (one of them a bare real-number hole) collapsed to ONE anchor statement | 4 errors, 4 holes | wilder/strongbsd-cowboy-four-clean-statements |
| OM215b | **LC38a's proved rank-0 anchor grafted in**: every Γ0 loop's real symbol is a rational multiple of the curve's period, so rank-0 rationality is proved | 3 errors, 3 holes | wilder/strongbsd-cowboy-anchor-grafted |
| OM216a | **rank-1 rationality derived** from the twist identity, the twist's own rank-0 rationality (now proved for every curve) and the Gram index | **4 errors = 4 named statements** | wilder/strongbsd-cowboy-rank1-from-gzk |

The anchor graft in OM215b used session 615217b5's work: the torus ODE, the real-period count, the library's elliptic
cohomology calibration and `FullBSDQ.LCLib.symbol_plus_rat`. Those files were copied into my head with the 13 library
imports they need; 615217b5's own files were not edited.

## What is open, exactly as the kernel states it

Each statement below was lifted out of OM216a by the Frontier Formalizer as a standalone theorem
(`work/cowboy-om211a/search3b/OM216a_fullBSD_Q.needs.lean`).

1. **`Q2a_gross_zagier_kolyvagin_twist`** (rank 1): there is a curve ED over Q, an L-function LD of ED with
   Re LD(1) ≠ 0, a rational c ≠ 0, and r points P independent modulo torsion, with
   `Re L^(r)(1) / r! * Re LD(1) = c * (period E * period ED) * det (neronTateMatrix P)`.
2. **`Q2a_rank_ge2_rationality`** (rank ≥ 2): `∃ t : ℚ, Re L^(r)(1) / (period E * regulator E) = t`.
3. **`Q2a_ell_part_good`**: for every prime ℓ dividing neither #tors nor ∏c_p, `padicValRat ℓ t = padicValNat ℓ #Sha`.
4. **`Q2a_val_identity_bad`**: for every prime ℓ dividing #tors·∏c_p,
   `v_ℓ(num t) + 2·v_ℓ(#tors) = v_ℓ(den t) + v_ℓ(#Sha) + v_ℓ(∏c_p)`.

What closes them: Gross-Zagier plus Kolyvagin for (1); rationality beyond rank one for (2); Mazur control plus both
divisibilities of the cyclotomic main conjecture (Kato, Skinner-Urban, the signed versions at supersingular ℓ) for (3);
and the same at the bad primes for (4). A census of the whole OAI library SOURCE on the box (not just the compiled 8%)
found 0 files naming Gross-Zagier, Heegner or Kolyvagin. The only "Kato" hits are Kato-Trihan for function fields, and
for Q the library holds weak BSD and the period/twist machinery (ledger `wilder/strongbsd-cowboy-library-census`).

The Formalizer's refutation tool fired against each statement as written. None was refuted: all four stand against
every refuter kind that ran to its end (`work/cowboy-om211a/head1`, `head2`).

## The Frontier Formalizer, used the whole time, and made stronger

The local checkout matches `github.com/jaredwilder/frontier-formalizer` (8f269a8). Its lift, search, refutation and
probe tools ran on every head from OM211a onward. Three of its bugs blocked it on the private build tree, and all three
are fixed in the machine, each reproduced before the fix and gone after it:

| Fix | File | Proof | Ledger key |
|---|---|---|---|
| A namespace on an `open` line is no longer refused as a missing declaration (the gate had refused OM216a over `...CForms.Kuga`) | `oracle/frontier_formalizer/offense_names.py` | selftest 9/9 with a positive control | ops/formalizer-names-namespace-not-declaration |
| The probe reads an optional extra build tree (`XLP`) from the fire script, so private-tree heads can be attacked | `oracle/frontier_formalizer/offense_probe.py` + `graph/om_priv.sh` | selftest 19/19; 100 attacks judged on OM216a | ops/formalizer-probe-private-tree |
| A lift whose shot is identical to one already fired reads that fire's log instead of finding nothing | `oracle/frontier_formalizer/offense_lift.py` | selftest 16/16; the second lift of OM216a read 4/4 statements | ops/formalizer-lift-identical-twin |

The whole-proof shot tool `graph/ff_shot.py` gained a paren refusal and a closed-pipe guard (selftest 19/19; ledger
`ops/ff-shot-paren-refusal`, `ops/ff-shot-closed-pipe-safe`).

## Campaigns run and their verdicts

- **`wilder-bsd-ell-part-good-primes`** (forged on your word "Forge the campaign"; problem
  `graph/wilder/WP-bsd-ell-part-good-primes.md`, lint OK).
  - **Progress:** 42 of 50 rounds, on the shared box. Its numeric gate item is MET: `p1_ell_part_identity = 1.0`, so
    v_ℓ(t) = v_ℓ(#Sha_an) holds on its curves, positive rank included.
  - **Proved:** 20+ results kernel-checked. The real ones are the support reductions (the identity at every prime
    follows from the identity on a finite set), the control-theorem algebra, and the anomalous-prime fact (for ℓ ≥ 7,
    a² ≤ 4ℓ and a ≡ 1 mod ℓ force a = 1).
  - **Still missing:** the bridge metric and the HARD Lean row.
  - **Integration:** all of its math is kept as code with box selftests: `graph/ell_part_support.py` (6/6) and
    `graph/ell_part_control.py` (16/16). The desk set every result aside because none closes hole 3. One result
    (`bsd-p3-lambda-need`, Z_ℓ[[T]] ≅ itself by refl) was read as vacuous and refused.
  - Ledger: `wilder/bsd-ell-part-good-primes`.
- **`wilder-bsd-rank0-value-general`:** 50 of 50 rounds, ASK_OPERATOR. Re-queued on the proved rank-0 anchor. The desk
  ported its 24 results to `graph/bsd_rank0_valuation.py` (selftest 9/9 on the box) and set them aside, because they
  assume the valuation identity.

## Where everything lives

- **Repo (this PC):** `oracle/evidence/solve-strongbsd-20261221/`. It holds:
  - heads OM189-OM216 (`*_fullBSD_Q.lean`), their logs (`logs/`) and their specs (`graph/specs/`);
  - the Formalizer runs (`work/cowboy-om211a/`);
  - the campaign (`oracle/evidence/msl-machine/campaigns/wilder-bsd-ell-part-good-primes/`).
- **Archives (this PC, sha256-verified):** `box-archive/`.
  - `box-archive-20261226.tgz` (224,720,543 bytes, sha256 d0f5dc5e…ed97): every box-only file, i.e. 4,043 entries
    from the library tree's untracked shots and logs plus /root, compiled build files excluded.
  - `a882bdba-results-20261226.tgz` (sha256 90d933d2…1f4e): this session's heads, logs, specs, Formalizer runs,
    campaign, tools.
  - `box-delta-20261226.tgz` (sha256 461668…2c83): files changed on the box after the first archive.
- **B2:** `b2://oracle-data-corpus/box-offload/strongbsd-campaign-2-final/b2-out-20261226-20261226T004801Z.tar.zst`
  (all three archives above, 338,967,933 bytes, VERIFIED: B2 size = bytes streamed). The receipt is the last line of
  `oracle/ledger/b2-box-offloads.jsonl`. Restore: presign a GET for the key, then `curl -s "<url>" | zstd -d | tar -xf -`.

The shared BSD box, Vast 67380529 ($0.46/h), was destroyed on 2026-12-26 at 00:51:31Z through
`oracle/crown/agent/owners_vastdown.py`. That ran after all three archives were home and verified on B2, and after
`LC/box_quiet_watch.sh` read the box quiet three checks in a row. A fresh provider listing shows the box absent; the one
live rental left, 67991682, is not a BSD box. To fire the heads again, the private build tree is rebuilt on a new box by
`LC/box_private_build.py`.

## One command per headline

| Headline | Regenerate |
|---|---|
| The whole proof at 4 named statements | `bash LC/lc_fire.sh --priv OM216a_fullBSD_Q.lean` |
| Rank-0 rationality proved | `bash LC/lc_fire.sh --priv OM215b_fullBSD_Q.lean` |
| The p-part on one identity | `python graph/ff_shot.py OM211a_fullBSD_Q.lean NEW.lean graph/specs/OM212a.json --fire` |
| The four statements as standalone theorems | `python oracle/frontier_formalizer/offense_search.py head --root oracle/evidence/solve-strongbsd-20261221 --fire OM216a_fullBSD_Q --script graph/om_priv.sh --out DIR` |
| Their refutation check | `python oracle/frontier_formalizer/offense_head.py head NEEDS.lean --root oracle/evidence/solve-strongbsd-20261221 --out DIR` |
