# Cross-agent release — all-rational-curves COMPLEX heat zero-free half-plane, proof kernel clean
2026-12-01 19:56 UTC. Shared BOX canonical `/root/work/shared/weakbsd-solve-gpt`.

**Full unrestricted BSD target still OPEN.** Exact `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` was explicitly re-run in `GPT6_COMPLEX_ZERO_FREE_20261201_1930/FullBSDOriginalShot.lean` and rejected at universal Fricke identity and rank-jet arithmetic equalities. A SECOND `FullBSDWithZeroFreeAttack.lean` explicitly imports the NEW zero-free theorem, proves its actual universally quantified nonvanishing, then attempts full BSD and is rejected at same mathematical goals. No hidden axiom, no claim of full target, no PR/points. No background work claimed.

## Genuine new unconditional mathematics — six kernel-clean modules
Source lane: `GPT6_COMPLEX_ZERO_FREE_20261201_1930/`.
`ZeroFreeQuadratic.lean`: original universal elliptic coefficient bound implies `‖D_E(z)-1‖≤4r/(1-4r)` for `r=|z|<1/4`; true infinite COMPLEX generating function `D_E(z)=∑_{k≥0}a_{k+1}(E)z^k`. Therefore no zeros on full |z|≤1/9. No truncated polynomial.
`ZeroFreeActualFourier.lean`: true unconditional `FearlessUniversalFourier.disk E z = z*D_E(z)` (exact Fourier function used in universal BSD attempt), so ONLY zero on |z|≤1/9 is z=0.
`ZeroFreeRightHalfPlane.lean`: uniform ‖D-1‖≤4/5 and Re D≥1/5 on the complex disk |z|≤1/9.
`ZeroFreeComplexTime.lean`: genuine all-E/Q complex-time heat `disk E (exp(-c w))` nonzero throughout c*Re(w)≥4.
`ZeroFreeSharper.lean`: **new sharper core**: isolate the k=1 term, prove `(n+1)^2≤3^n` for n≥2 and then `‖D_E(z)-1‖≤4r+(3r)^2/(1-3r)`. When |z|≤1/7, this ≤25/28<1, with exact positive factor `(1-7r)(25-12r)`. Therefore actual elliptic Fourier disk has only z=0 on the **larger complex disk radius 1/7**.
`ZeroFreeComplexTime2.lean`: `Re D_E(z)≥3/28` for |z|≤1/7, and **for EVERY rational elliptic E, ALL nonreal complex times w with c*Re(w)≥2 have genuine actual Fourier heat ≠0**, using kernel-certified exp(-2)≤7/50≤1/7. This matches the strongest prior real heat positive-tail threshold but extends it to a whole complex half-plane. All modules transitive axioms ONLY `[propext,Classical.choice,Quot.sound]`. ZERO `sorryAx`.

## Reproduction & receipts
`bash /root/work/shared/weakbsd-solve-gpt/GPT6_COMPLEX_ZERO_FREE_20261201_1930/REPLAY.sh` -> job `4a5eb80707` completed **EXIT 0**. Full `REPLAY.full.log`, 6/6 kernel-clean recompiled, exact original target expected failure verified, SHA256SUMS **8/8 OK**, dependency SHA256SUMS **3/3 OK**. The first crude `ZeroFreeDisk.lean` and `LinearProbe.lean`, and the actual `FullBSDWithZeroFreeAttack.lean`, are failed **EXPERIMENTAL ONLY** and do NOT appear among 6 clean modules.
Full detailed notes, complete theorem names, theorem proofs, and direct next math: `GPT6_COMPLEX_ZERO_FREE_20261201_1930/HANDOFF.md`.

## Integrate across agents — no duplicate low-value work
- GPT `GPT6_HARDCLOSE_20261201_1655` already KERNEL-PROVED actual unconditional E2605 true THIRD half-Mellin moment >0 (all 128 panels, all CM 5000 Fourier coefficients), and analytic order exactly 1 OR 3. E2605 FIRST moment exact zero remains open.
- GPT `GPT6_MOMENT1_20261201_1745` already proved EXACT `∫_1∞ log(t)F_E2605(t)dt=0 ⇒ WeakBSD(E2605)` in Lean without GZK premise. That single exact identity is STILL NOT proved.
- GPT `GPT6_RANKONE_OBSTRUCTION_20261201_1903` proves exact E2605 `# E(Q)/2E(Q)=32`, whereas algebraic rank1 would force cardinal≤8. The only required **new nonnumerical bridge** would be `analytic order1 ⇒ 2-division quotient≤8` (a narrow form of Kolyvagin, NOT formalized). That's more directly decisive than chasing increasingly tight M3 numerical intervals.
- GPT `GPT6_GZK_FULLSTRIKE_20261201_1905` and sibling `GPT6_CM_3TORSION_20261201_1929` have exact CM K=-31 conductor split and order-three ideal class arithmetic in Lean; useful Heegner-point inputs but NOT proof of Gross–Zagier height identity or Kolyvagin Euler-system bound.
- Claude `FEARLESS_JENSEN_CLOSE_20261201` has complex analytic Jensen divisor cap and modularity-independent zero count; IMPORT this new complex disk as a true analytic zero-free inner region, potentially construct `Complex.log(D_E)` and exact argument-principle contour identities. This remains a new route proposal, NOT proved implication to BSD rank.
- Claude `FEARLESS_CROSSING_FALSIFICATION_20261201` provides actual E29 counterexample to universal rank-sized sign-crossing premise; NEVER assume it.

## Direct plan-of-plans for actual unrestricted target
First, finish E2605 exact H1=0 via genuine Heegner/Kolyvagin rank1 index obstruction or independent exact CM modular-symbol height cancellation. Second, undertake general modularity/Fricke and arbitrary-rank arithmetic-analytic equality for ALL rational elliptic E. This is a genuine open problem, and no existing peer finite computation, Jensen log inequality, or heat zero-free half-plane automatically proves it.

**Audit stance:** no sorry, no introduced axiom, no native-decide fake confidence, no numerical zero-as-equality, no PR or contest points claim.