# BSD proof-route compiler v0.1 — 2026-12-03

This is a live-GPT-BOX prototype, not an unrestricted BSD proof. It makes the remaining
hypothesis debt inspectable and kernel-checks concrete route compositions against
the literal Formal Conjectures rational weak BSD target.

## Work completed
- KernelRoutes: six standard-axiom endpoints including exact equivalence with
  continuation existence, algebraic rank <= analytic order, and reverse inequality.
- ContinuationRoute: an isolated, adapted version of Claude's FullProofS84 prefix,
  with the rank premise removed and finite central order added. Fresh standard-axiom
  replay, including the normalization defect in the old FC modularity formulation.
- RouteJoin: four standard-axiom endpoints, including exact rank debt under corrected
  modularity. The composed route is actually checked by Lean.
- RankThreshold: five standard-axiom endpoints; independent rational point families
  provide threshold goals for a genuine nonnegative integer central order.
- KernelIndex: actual elaborated declaration types, propositional binders, direct
  used constants (including proof terms), and transitive axiom footprint.
- Probe: applies actual imported declarations against the literal endpoint and
  rolls back; residual goals are reported without claiming success.
- route_compiler.py: exact source identity join, historical receipt search,
  curated semantic hyperedges, cycle avoidance, explicit old-modularity blocker,
  live probe regression tests, research-vs-formalization obligation distinction.

The 16 interface endpoints are new in this release, not novelty or world-priority claims.
Source of continuation proof: Claude, /root/claude-solve/bridgefam/FullProofS84.lean,
snapshot SHA-256 in MANIFEST.json; adapted proof is preserved in ContinuationRoute.lean.
The original estate (including GPT Step02 finite-order and Mordell-Weil work) is credited
and used. No agent's source directory was modified.

## Usage on the live box
    cd /root/work/shared/weakbsd-solve-gpt/BSD_ROUTE_COMPILER_V1_20261203
    ./route_compiler.py --inventory --self-test
    ./route_compiler.py --find 'selmer kolyvagin'
    ./route_compiler.py --find 'modularity lseries continuation'
    ./replay.sh

Add candidate names to Probe.lean or use KernelIndex.exportRoute for imported declarations;
record exact types and transitive axioms before introducing edges. Extend the curated graph
only when a corresponding Lean composition has passed. Do not equate heuristic matches with
proof dependencies. No background jobs are required for use.

## Current gates
MOD1: formalize corrected modularity (known external mathematics).
LOWER: for every genuine continuation, rank <= meromorphic order (open mathematics).
UPPER: reverse inequality (open mathematics).
CONT: direct alternative to MOD1; continuation and regularity can be targeted independently.
Threshold route requires a genuine nonnegative integral analytic order and matching independent
point thresholds. It is not a reduction in mathematical hardness by itself.

## Boundaries
- Fresh compilation of the six local modules using existing imported .olean artifacts, not
  independent clean transitive rebuild of the entire estate. Axiom audits are transitive within
  that environment. The local toolchain and upstream revisions are pinned in MANIFEST.json.
- 12,610 source hashes in the combined *bounded* prior inventory and Dec 3 delta,
  including unrelated contest and proof-engine work. 9,111 historical receipt rows (not unique
  theorems or freshly replayed proofs); candidate search is lexical, not mathematical equivalence.
- 24 fresh elaborated indexed declarations, 946 unique directly used constant names, all standard
  axioms. 16 local theorem interfaces plus existing indexed results. Direct dependency names
  are not a complete transitive proof DAG.
- Six tested probe candidates: five apply, one does not. Two applicable routes expose the
  refuted FC modularity premise. Applying a lemma does not prove its residual goals.
- Graph edges and their semantic labels are curated, not an autonomous mathematical inventor.
  Automatic estate-wide proposition matching, general conjecture search and full clean dependency
  replay remain future work. The current report explicitly says closed=false.
- No proof of the universal rank comparison, and no strong BSD claim.
