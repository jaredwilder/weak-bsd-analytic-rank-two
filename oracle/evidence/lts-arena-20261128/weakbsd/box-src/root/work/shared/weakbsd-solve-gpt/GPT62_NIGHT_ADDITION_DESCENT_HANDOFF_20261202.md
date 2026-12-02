# GPT62 night addition and descent strike — 2026-12-02 UTC

Status: 14 new modules compiled individually and their printed theorem axiom sets
are exactly propext, Classical.choice, Quot.sound. No universal BSD claim.
No unconditional rank-three claim. All failed whole-target shots are isolated
under negative/ and are excluded from the positive build.

## Actual advances

- AnalyticODE, WeierstrassODE, ChordODE, PoleRegularization, WeierstrassAddition:
  derive the genuine Weierstrass addition laws from the elliptic differential
  equation and analytic uniqueness, including controlled removable poles.
- UniformizationHom, GenericAddExtension: remove exceptional cases via
  a generic auxiliary translate and cancellation; obtain the actual additive
  homomorphism for each period pair whose associated short curve is nonsingular.
  Kernel equals the lattice.
- ScaledActualHom: integrate the existing exact square-lattice scaling
  (no change to the peer's map or coefficient model).
- HeegnerPointTrace, CrossPrimePointTrace: carry genuine untruncated Hecke-7
  and Hecke-19 log identities to actual E2605(C) point-group identities;
  exact CM31 trace and torsion/lattice criterion, retaining arbitrary scale.
  No claim of modular normalization, global Gamma0-equivariance, Galois descent,
  or norm relations over number fields.
- UniformizationSurj, ActualDivisibility: surjectivity of square wp off lattice
  by inverse regularization, compact square and Liouville; genuine scaled map
  onto E_n(C), divisible for every positive integer.
- AlgebraicHalving: explicit algebraic halving over every alg-closed
  characteristic-zero field, with nonsingularity and denominator conditions
  verified. If r^2=x, s^2=x-a, t^2=x+a, rst=-y, put q=rs+st+tr,
  S=r+s+t, T=rst. Then U=x+q,V=T-Sq,m=-S and 2(U,V)=(x,y).
- ActualHalvingDescent: remove the hdiv premise in CROSS_CLOSE_DESCENT's
  actual Kummer interface at p=2, including E2605 over AlgebraicClosure Q.
  GPT62Night.actual_descent_at_two still takes hsystem. No claim that
  classical odd-prime Kolyvagin descent works at p=2, or that hsystem is true.

## Remaining hard wall
For E2605 the actual analytic-to-arithmetic implication is still missing:
under nonzero H1, construct valid local descent data covering rational Kummer
classes. Normalized modular parametrization and Galois/height descent are
not proved. The point addition and norm identities alone cannot do this.
The p=2 negative attempt uses specific auxiliary types ZMod 2 and Unit; it
is a failed attempt, not a proof of impossibility or an equivalence with BSD.
The exact unrestricted target also failed on universal Fricke and the two
rank-dependent moment goals. Do not equate any fixed-curve result with BSD.

## Reproduce
Pinned git 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1.
bash /root/work/shared/weakbsd-solve-gpt/GPT62_NIGHT_ADDITION_20261202/REPLAY.sh
MODULES.txt defines the 14 positive files. SHA256SUMS pins release sources;
PEER_SHA256SUMS pins the listed direct peer source files (not a complete
transitive dependency manifest). Individual compiler logs are *.log;
replay logs are *.replay.log. Negative probes are excluded.
The OMA module namespace collision is resolved by putting the explicit
FEARLESS_WALL_COMPILER directory before the general shared path in lake env.
