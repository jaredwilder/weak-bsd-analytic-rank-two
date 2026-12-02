# GPT62 morning rational Frobenius coset strike — 2026-12-02

Status: 11 positive Lean modules individually compiled exit 0. 37 named
endpoint axiom audits clean, no sorryAx, no native_decide, no new axioms.
Own and selected direct peer hashes verified. Full sequential rebuild
script supplied; no claim of complete independent replay in this session.

## Main new result
K71FrobeniusCoset.lean, finite_coset_inert_square:
For actual E2605 residual torsion in L71=algebraic closure of Q(sqrt(-71)),
two independent locally constant H71 cohomology classes of the same
specified conjugation sign and a matching nonzero eigenfunctional admit
an actual finite normal intermediate extension over Q and g outside H71
such that for every q in the fixing subgroup, g*q remains outside H71,
its square belongs to H71 and acts trivially on torsion, and the projected
cocycle evaluations at its square are 1 and 0. This is a genuine
rational Galois coset, NOT an arithmetic prime realization theorem.

## Proof stack (all positive)
IndependentProjection: common nonzero projection of independent classes
attains all F3^2 pairs on any prescribed residual coset. Uses full image
for every nonzero linear combination, without assuming End_G(T)=F3.
ActualHeegnerSelection and K71Selection: actual finite normal quadratic
level and alternate K71 specialization. Contemporaneous peer independently
proved related projected selection; no claim of mathematical priority.
InertSquareSelection: generic actual square formulas for both same-sign
and opposite-sign selections under parity and eigenfunctional hypotheses.
K71Conjugation: actual complex conjugation on algebraic closure, order
two and restriction to star on K71; not in the quadratic subgroup.
K71RationalSubgroup: genuine subgroup identification, normalizes under
conjugation, squares of outside elements.
K71RationalAction: identifies rational and quadratic base-changed
curve and transports actual point and torsion actions.
K71ActualSquare: true H71 residual cardinal nine, irreducibility,
central scalar and full image. Actual inert square selection.
KummerParity: plus/minus parity forced by parity of underlying point,
independent of representative on residual kernel.
K71RationalFiniteLevel: open quadratic and residual kernels,
locally constant cocycles yield actual finite normal rational extension.
K71FrobeniusCoset: end-to-end same-sign rational coset square selection.

## Exact remaining wall (NOT closed)
ActualH1Close.lean in negative/ was run with new K71FrobeniusCoset and
peer CM71Kummer. It fails on precisely:
  hNonzero : not FearlessExplicitClose.H 1 = 0
  goal: exists D, forall x, K71RationalKummer x in D.S.
The actual rational Kummer image has cardinal at least 27; the existing
descent contradiction would force at most 3. Need actual seed and local
arithmetic relations to produce D under nonvanishing H1. In particular:
analytic derivative -> actual algebraic Heegner height/nonzero seed;
a suitable prime detecting the seed (p=3 not guaranteed by a 7-element
class or by reduced form enumeration); required parity and matching
eigenfunctionals for the actual classes; arithmetic Frobenius realization
with all local restrictions; genuine finite-singular comparison, local
Tate pairings and global reciprocity. No such facts have been inserted
as axioms. The original unrestricted theorem was also attempted and
rejected at universal Fricke and the two rank-dependent moment laws.
No points/PR/full proof.

## Peer morning audit
Peer GPT6_MORNING_CM71_REAL_CLASSGROUP_ORDER7_HANDOFF_20261202.md
reports and independently checks an actual class of exact order seven
(not a proof of full class group cardinality), seven-point Hecke norm
and infinitely many genuine candidates with exact v3(p+1)=1.
Peer CROSS_CLOSE_MORNING_20261202/CM71Kummer.lean has rank-three
rational Kummer injection into K71, continuity and contradiction.
Overnight numerical job 252cf3fe01 finished exit 137, NOT a kernel
proof of E80755 positivity. Fast VM evaluation agrees with Python.

## Reproduce
bash /root/work/shared/weakbsd-solve-gpt/GPT62_MORNING_INDEPENDENT_20261202/REPLAY.sh
MODULES.txt, SHA256SUMS, PEER_SHA256SUMS, positive .lean/.olean/.log and
isolated negative source/log files supplied. Selected direct peer
manifest is not a full transitive dependency lock.
