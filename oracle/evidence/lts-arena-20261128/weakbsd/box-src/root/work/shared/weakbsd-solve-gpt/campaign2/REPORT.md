# weakBSD — second consolidated SOLVE campaign, 2026-11-30

## Verdict
OPEN. No accepted unrestricted proof and no points or PR claimed. The exact target remains
`type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
This is a consolidated technical execution, not completion of the strict 29-reply SOLVE doctrine.

## Lay of the land
Other lanes' handoffs reviewed: GPT62_RACE_HANDOFF_20261130.md,
FEARLESS_BATCH_HANDOFF.md, GPT6_ENDTOEND_README.md,
GPT6_CAMPAIGN_20261130/FINAL_HANDOFF.md, FEARLESS_CAMPAIGN_HANDOFF.md,
FEARLESS_990_ADDENDUM.md and GPTConsolidated_REPORT.md.
Previous verified infrastructure includes Mordell–Weil finite generation,
absolute convergence and normalization, prime-power matching/modularity bridge,
meromorphic scaling-order equivalence, and refutation of the R2.H1 premise.
Fearless lane's 990b1 numerical/interval example warns against equating raw
q-series sign changes with rank. It is not a counterexample to BSD.
These are credited prior/parallel results, not discoveries claimed by this lane.

## New checks
13 source modules, 39 declarations with clean final axiom audits (see CLEAN_DECLARATIONS.json).
- EulerCorrection: finite analytic-unit corrections preserve order; conditional corrected continuation; good/bad polynomial tests.
- Residue: signed logarithmic residue limit for all finite integer meromorphic orders; conditional closure.
- MeromorphicFinite: finite order for genuine continuations; exact log-residue iff.
- Convolution: entire finite Dirichlet polynomials, prime-power convolution clearing, conditional closure.
- ClearingPatch: isolated denominator zeros can be patched without changing central order.
- HalfplanePatch: global meromorphic model matching in Re(s)>2 can be patched to match pointwise in Re(s)>3/2.
- ResidueBand: half-unit integer separation and exact sparse-filter BSD equivalence.
- Joint: combine finite clearing, smaller-halfplane matching, multiplicativity, and sparse residue on the model.
- Controls: monomials with signed order, rejection of wrong integer bands, good/bad Euler units, singular factor countercontrol.
- WholeEquivalent: exact full-target iff corrected prime-power residue certificate; converse with P=Q=1.
- ArithmeticResidue: dyadic torsion-free quotient logarithm equals rank; exact full-target iff sparse arithmetic-residue law.
- PrimeLog: normalized Dirichlet inverse exists; convolution with logarithm-weighted coefficients yields negative log derivative in convergence domain, conditional on inverse summability.
- LocalEuler: prime-power convolution sum, quadratic recurrence clearing, matching recurrences imply matching prime-power coefficients.

## Numerical experiment
Five reference curves, ranks 0–4; reference ranks used only for scoring. 50/50
samples in correct half-unit band, 50/50 after multiplication by 1−2^(-s),
50/50 shifted by one after multiplication by s−1, no adjacent wrong bands.
Max observed coarse/fine grid disagreement 9.39684e-8, NOT an interval bound.
Reuses curve data and coefficient generation from credited FearlessScaleExperiment.py.
Not a proof of universal rank equality.

## Remaining walls
A: construct actual globally meromorphic model for each rational elliptic curve,
prove matching coefficients or finite polynomial corrections (all primes incl bad).
B: prove eventual half-unit logarithmic-residue estimate on a nontrivial approach
filter, using the arithmetic dyadic quotient count. This is equivalent to BSD,
not an unconditional estimate. No Sha premise required.
C: combine and compile the exact original theorem without sorryAx.
Optional: prove sufficient inverse summability to exploit PrimeLog analytically.

## Execution evidence
FullTarget.log contains four fresh diagnostic attempts. rounds/results.json
contains final 29 technical phase statuses and paths. Timeout batches retained
as .first.log/.first.exit where rerun. No false proof acceptance. No claim
that every required individual doctrine gate was fulfilled.
