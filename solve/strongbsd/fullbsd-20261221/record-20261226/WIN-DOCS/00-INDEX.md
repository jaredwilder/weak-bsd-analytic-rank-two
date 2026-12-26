# Strong BSD over ℚ: the deep win docs of every BSD session (2026-12-24 to 12-26)

Five sessions worked the frozen theorem `fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`
(statement sha bba90fc249f71e7c) with the Frontier Formalizer and the Lean kernel. Each one wrote its own doc;
this page is the map. Every Backblaze claim below was re-checked against B2 by session 51cd1dee
(`b2_verify_bsd.py`, 2026-12-26 00:45 and 01:10 UTC): every object exists at exactly the size its session claimed.

## The headline across all five

- **Strong BSD at one kernel error.** The whole proof stands at one open goal, the order of Sha, in the LC line
  (`LC67a_fullBSD_Q.lean`). That file has the rank-0 lattice comparison in both signs, the modular parametrization,
  the sign of the functional equation (−1)^rank, rank read off the modular form, and L^(r)(E,1) at every rank as an
  explicit integral of the form. *(615217b5)*
- **The rank-0 period comparison built a second, independent way.** A curve-side proof through the real locus of ℘,
  with one-root and three-root branches, plus the library plus-period comparison. Re{S}_f/Ω_C ∈ ℚ for every curve,
  and SOLVE7_36 is at 3 errors. *(51cd1dee)*
- **Galois cohomology for the Sha side.** The δ map and its long exact sequence; the unconditional descent sequence
  0 → E(K)/nE(K) → Sel⁽ⁿ⁾ → Ш[n] → 0; #E[m] = m²; base change of Sel and Ш up towers; **Mazur's control theorem over
  any ℤ_p-extension**, with H² = 0 and the ℤ_p splitting. All with standard axioms only. *(54ad0256)*
- **The whole proof reduced to four named statements, each refutation-checked.** The four are rank-1 (the Gross–Zagier–Kolyvagin twist
  identity), rank ≥ 2 rationality, the ℓ-part v_ℓ(t) = v_ℓ#Sha at good primes, and the valuation identity at primes dividing
  #tors·∏c_p. Rank-0 rationality is proved and the whole p-part rests on two statements (`OM216a_fullBSD_Q.lean`). Three Frontier
  Formalizer bugs that blocked the private tree are fixed, each with a selftest. *(a882bdba)*
- **The p-part of the BSD formula from the Iwasawa main conjecture, in one kernel-checked proof.** `end_to_end_p_part`
  (I149, 177 declarations, standard axioms) constructs the p-adic L-function L_p ∈ ℤ_p⟦T⟧ with L_p(0) = c from the Mazur–Tate
  elements. With Kato's and Skinner–Urban's divisibilities and Greenberg's condition, it gives the p-part identity. It sits on a
  143-file Iwasawa-algebra library (246 std-axiom theorems: complete Nakayama, Mazur's Euler formula, both Sha p-part inequalities).
  The vault is at full strength: PRs #28–#47 merged, and **PR #48 (the p-part machine plus the SEL1–SEL14 Selmer side) is open and
  waiting for your merge**: https://github.com/jaredwilder/weak-bsd-analytic-rank-two/pull/48 *(c16e2f73)*

## The docs

| Doc | Session | What it covers |
|---|---|---|
| [615217b5-lattice-comparison.md](615217b5-lattice-comparison.md) | BSD Lattice Comparison | 7 → 1 kernel errors; the rank-0 lattice block; 24 volleys of theorems for every curve over ℚ |
| [51cd1dee-solve7-period-comparison.md](51cd1dee-solve7-period-comparison.md) | StrongBSD (/solve 7) | the curve half and form half of the period comparison; SOLVE7_36 at 3 errors |
| [54ad0256-galois-cohomology.md](54ad0256-galois-cohomology.md) | Continuous Galois cohomology | δ map, Kummer, Selmer/Ш sequence, base change, control theorem (SEL1–SEL14) |
| [a882bdba-obligation-graph.md](a882bdba-obligation-graph.md) | Strong-BSD obligation graph | OM198a → OM216a: 7 errors to 4 named statements; the ℓ-part campaign (42/50, numeric gate met); three Formalizer fixes |
| [c16e2f73-vault.md](c16e2f73-vault.md) | Vault strong-BSD + README | the Iwasawa p-part machine (I1–I150b), the curve's p-adic L-function, both Sha p-part inequalities, the vault PRs #28–#48; 273 ledger rows in its appendix |

## What is still open (the kernel's own goal, in the most advanced head)

`LC67a_fullBSD_Q.lean`, theorem `LC_leading_term_formula`:

```
⊢ ↑(Nat.card ↥E.tateShafarevich) =
    (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re * ↑(Nat.card ↥(AddCommGroup.torsion E.Point)) ^ 2 /
      (↑(Module.finrank ℤ E.Point).factorial * (period E * Affine.Point.regulator E) *
        ↑(toProjective E).tamagawaProduct)
```

The Galois-cohomology line attacks it from the Sha side. There, the control theorem's one remaining input is the
points defect E(L_{∞,w})/(E(L_v)+m·E(L_{∞,w})).

## Backblaze (bucket `oracle-data-corpus`), verified 2026-12-26

| Session | B2 location | Verified |
|---|---|---|
| 51cd1dee | `archives/strongbsd/51cd1dee-solve7.tar.gz` | 467,095 B, sha256 4e9abef6… (upload read-back + size re-check) |
| 615217b5 | `strongbsd/615217b5-lattice-comparison/20261226/` (lc-line-local 26,594,258 B; lc_build_real 107,946,028 B; lc_build_links 1,672,660 B; MANIFEST 618 B) | 4 of 4 at claimed size |
| 54ad0256 | `datasets/data-bridge/solve-oraclehope/strongbsd-selmer-54ad0256/` | 91 objects, 1,289,235 B (91 claimed) |
| a882bdba | `box-offload/strongbsd-campaign-2-final/b2-out-20261226-20261226T004801Z.tar.zst` (box archive 224,720,543 B + session results + box delta written after the `gp` job ended) | 338,967,933 B at claimed size; receipt VERIFIED, sha256 53eb6d80… |
| c16e2f73 | `strongbsd/c16e2f73-vault/20261226/` (c16-campaign-local 81,448,667 B incl. `c16_box.tgz`; vault-repo bundle 108,153,084 B; vault-lean-repo bundle 18,862,353 B; MANIFEST) | 4 objects, 208,464,716 B; every sha256 matched on read-back (receipt `logs/wave54f-c16/b2/B2-RECEIPT.json`) |

## The box

**Vast 67380529 (128 cores, $0.456/h) is destroyed.** The obligation-graph session destroyed it at 00:51:31 UTC, after
three quiet checks (00:49:53 to 00:50:59) and after its offload was verified on B2. An independent box listing at
00:53 UTC shows it gone; the only rental still billing is 67991682 (RTX 3090, not a BSD box). The
`wilder-bsd-ell-part-good-primes` campaign was taken down at round 42 of 50 first. The `gp` job's output streamed into
the campaign's local logs, which sit inside `a882bdba-results-20261226.tgz` (ledger `ops/strongbsd-box-shutdown-20261226`).
For regeneration: the TauCeti-based SEL files need the `/root/c16_build` overlay. Its sources are in `c16_box.tgz`
(oleans excluded), so it rebuilds from source, and the LC private tree is on B2 (`lc_build_real` + `lc_build_links`).
