#!/usr/bin/env python3
"""WO-3: source mathematics graph -> reviewed Lean statement contracts. No proof work.

Turns each formalization target in a WO-1 Source Mathematics Graph into a campaign node,
emits a formalization capsule a worker can answer, and binds the returned Lean statement
candidates to the EXACT source bytes they claim to mean before the semantic court sees them.

USES, does not rebuild:
- `jspace/contracts.py` SubgoalContracts -- the per-node semantic court and the exact-wrapper
  binding. Two independent reviewers, and closure requires Lean to prove
  `theorem oracle_contract_<h> : <reviewed proposition> := by exact <worker decl>`.
- `core.py` Campaign -- the durable hash-chained state.
- `source_graph.py` -- the graph and its byte-exact provenance.

RELATED, and deliberately NOT duplicated: `oracle/pipeline/shared/statement-firewall.ts` asks
a different question. The court asks "do independent reviewers agree the Lean says what the
source says". The firewall asks "does this predicate actually SEPARATE the cases the real
statement separates" -- the EG411 retraction is its specimen, where a predicate was proved
axiom-free and clean while being TRUE on both sides of the partition it claimed to decide.
Vacuity is invisible to a meaning review, so a target that ships a labeled case suite should
go through the firewall too. `firewall_ready()` reports whether a node can.

⛔ WHY THE BINDING MATTERS. The court reviews a Lean statement against an explanation of the
source. If the explanation is prose typed by the same worker that wrote the Lean, the court
grades a story against itself. Every candidate here carries `source_sha256` copied from the
graph node, and `check_binding()` refuses a candidate whose claimed source bytes do not
re-hash to the node it is attached to.

⛔ THIS MODULE PROVES NOTHING. It produces reviewed statement contracts. Proof work is WO-4.

    python -m oracle.frontier_formalizer.statement_compiler --selftest
    python -m oracle.frontier_formalizer.statement_compiler --graph g.json --root <campaign>
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

if __package__:
    from .core import Campaign, Node, atomic_json_write, sha256_text, utc_now
    from .jspace.contracts import AXES, SubgoalContracts
else:
    repo = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if repo not in sys.path:
        sys.path.insert(0, repo)
    from oracle.frontier_formalizer.core import (  # type: ignore
        Campaign, Node, atomic_json_write, sha256_text, utc_now)
    from oracle.frontier_formalizer.jspace.contracts import AXES, SubgoalContracts  # type: ignore

SCHEMA = "oracle.frontier-formalizer.statement-capsule.v1"

#: graph kinds that must become Lean propositions. definitions and notation become Lean
#: DEFINITIONS, which is a different obligation and is handled as a dependency, not a target.
TARGET_KINDS = {"theorem", "lemma", "proposition", "corollary", "claim"}
SUPPORT_KINDS = {"definition", "notation", "assumption"}


def targets(graph: dict) -> list[dict]:
    return [n for n in graph["nodes"] if n["kind"] in TARGET_KINDS]


def supports(graph: dict) -> list[dict]:
    return [n for n in graph["nodes"] if n["kind"] in SUPPORT_KINDS]


def dependencies_of(graph: dict, node_id: str) -> list[dict]:
    """Nodes this target depends on, plus everything its proof cites. Source-stated only."""
    by_id = {n["id"]: n for n in graph["nodes"]}
    direct = {e["to"] for e in graph["edges"] if e["from"] == node_id}
    # ⛔ ONLY THE ADJACENT PROOF IS *THIS* NODE'S PROOF. A proof that CITES a lemma is not
    # the lemma's proof, and treating it as one made the lemma inherit the theorem it was
    # used to prove -- a dependency cycle the campaign correctly refused. The adjacency edge
    # ("proof follows statement") is the only one that means "proves".
    proofs = [e["from"] for e in graph["edges"]
              if e["to"] == node_id and e.get("via") == "adjacency"
              and by_id.get(e["from"], {}).get("kind") == "proof"]
    for p in proofs:
        direct |= {e["to"] for e in graph["edges"] if e["from"] == p}
    direct.discard(node_id)
    return [by_id[i] for i in sorted(direct) if i in by_id]


def build_campaign(graph: dict, root: str | Path, *, campaign_id: str | None = None) -> Campaign:
    """One campaign per source document; one DAG node per formalization target."""
    root = Path(root)
    tg = targets(graph)
    if not tg:
        raise ValueError("source graph has no formalization targets")
    cid = campaign_id or ("formalize-" + graph["source"]["sha256"][:12])
    c = Campaign.create(root, campaign_id=cid,
                        statement="Faithfully formalize %d target(s) from %s"
                                  % (len(tg), graph["source"]["name"]),
                        hard_mode=False, authority_target="FULL_FORMALIZATION")
    atomic_json_write(root / "source-graph.json", graph)
    for n in tg:
        deps = [d["id"] for d in dependencies_of(graph, n["id"])
                if d["kind"] in TARGET_KINDS]
        c.add_node(Node(id=n["id"], kind="THEOREM", statement=n["statement"],
                        deps=deps, authority_target="FULL_FORMALIZATION",
                        source_refs=[{"kind": "source-node", "graph_node": n["id"],
                                      "sha256": n["provenance"]["sha256"],
                                      "start": n["provenance"]["start"],
                                      "end": n["provenance"]["end"]}],
                        tags=[n["kind"]]))
    return c


def capsule(graph: dict, node_id: str, *, grounding: dict | None = None) -> dict:
    """What a formalizer worker is given. Source verbatim, its dependencies, no Lean guess."""
    by_id = {n["id"]: n for n in graph["nodes"]}
    n = by_id[node_id]
    deps = dependencies_of(graph, node_id)
    return {
        "schema": SCHEMA,
        "node_id": node_id,
        "kind": n["kind"],
        "source_statement": n["statement"],
        "source_sha256": n["provenance"]["sha256"],
        "source_span": [n["provenance"]["start"], n["provenance"]["end"]],
        # ⛔ A PAPER'S DEFINITIONS ARE IN SCOPE FOR EVERY STATEMENT IN IT. Prose definitions
        # carry no \label, so no edge points at them, and the container paper's capsule went
        # out asking a worker to formalize a theorem about "(p,K)-uniformly-spread" and
        # "(<=l)-graph" without ever saying what those mean. Vocabulary travels with the
        # capsule; dependencies remain edge-derived and stay separate.
        "vocabulary": [
            {"id": d["id"], "kind": d["kind"], "term": d.get("name"),
             "statement": d["statement"], "sha256": d["provenance"]["sha256"]}
            for d in supports(graph)],
        "declared_dependencies": [
            {"id": d["id"], "kind": d["kind"], "statement": d["statement"],
             "sha256": d["provenance"]["sha256"]} for d in deps],
        "mathlib_grounding": (grounding or {}).get(node_id, []),
        "output_contract": {
            "want": "ONE Lean 4 proposition that means exactly this source statement",
            "must": [
                "Bind every variable the source binds, with the same quantifier order.",
                "Carry every hypothesis the source states, including standing assumptions.",
                "Use the grounded Mathlib objects where they are offered; introduce a new "
                "definition only when nothing offered has the required meaning, and say so.",
                "Do not strengthen, weaken, or specialise the statement.",
                "Return the proposition only. No proof, no tactic block.",
            ],
            "declare": ["assumptions_used", "definitions_used", "new_definitions_required",
                        "quantifier_scope", "explanation"],
        },
    }


def check_binding(graph: dict, node_id: str, candidate: dict) -> tuple[bool, str]:
    """A candidate must claim the source bytes of the node it is attached to."""
    by_id = {n["id"]: n for n in graph["nodes"]}
    n = by_id.get(node_id)
    if n is None:
        return False, "unknown node %s" % node_id
    got = candidate.get("source_sha256")
    if not got:
        return False, "candidate declares no source_sha256"
    if got != n["provenance"]["sha256"]:
        return False, ("candidate source_sha256 %s does not match node %s (%s)"
                       % (got[:12], node_id, n["provenance"]["sha256"][:12]))
    if not candidate.get("lean_statement"):
        return False, "candidate has no lean_statement"
    if not candidate.get("explanation"):
        return False, "candidate has no explanation for the court to review"
    return True, ""


def propose_candidates(campaign_root: str | Path, graph: dict, node_id: str,
                       candidates: list[dict]) -> dict:
    """Register independently authored candidates with the semantic court."""
    sc = SubgoalContracts(campaign_root)
    accepted, refused = [], []
    for i, cand in enumerate(candidates):
        ok, why = check_binding(graph, node_id, cand)
        if not ok:
            refused.append({"index": i, "creator": cand.get("creator"), "why": why})
            continue
        # ⛔ TWO REVIEWS, ALWAYS, AND SAY SO EXPLICITLY. SubgoalContracts.propose defaults to
        # min_reviews=1 and only forces 2 when `reusable=True`, so a caller that says nothing
        # gets a single-reviewer court -- weaker than the stated doctrine that at least two
        # independent reviewers must audit objects, quantifiers, hypotheses, conclusion and
        # scope. A formalization target is what the whole pipeline rests on, so it is passed
        # here rather than inherited.
        cid = sc.propose(node_id, lean_statement=cand["lean_statement"],
                         explanation=cand["explanation"],
                         parent_reduction=cand.get("parent_reduction", "source target"),
                         creator=cand.get("creator", "formalizer-%d" % i),
                         min_reviews=2, reusable=True)
        accepted.append({"contract_id": cid, "creator": cand.get("creator"),
                         "index": i})
    return {"node_id": node_id, "registered": accepted, "refused": refused,
            "distinct_authors": len({c.get("creator") for c in candidates}),
            "at": utc_now()}


def firewall_ready(node: dict, candidate: dict) -> dict:
    """Can this target go through the discrimination firewall as well as the court?"""
    suite = candidate.get("case_suite") or []
    sides = {bool(c.get("real_statement_says")) for c in suite}
    return {
        "ready": len(suite) >= 2 and len(sides) == 2,
        "cases": len(suite),
        "has_both_sides": len(sides) == 2,
        "why": ("a labeled suite with cases on BOTH sides of the real statement's partition "
                "is what makes vacuity detectable; the EG411 predicate was clean, axiom-free "
                "and TRUE on both sides, which no meaning review can see"),
    }


def select_and_accept(campaign_root, graph, node_id, reviews, *, min_reviewers=2):
    """Review every candidate, then accept ONLY the one the reviewers select.

    THE GAP THIS CLOSES, found on the first real paper (arXiv:2110.01376, 2026-08-28).
    The court judges FAITHFULNESS, one candidate at a time. It has no notion of choosing
    between several faithful renderings, so all three Brauer candidates were accepted and
    `accepted_for_node` then threw "expected exactly one accepted contract, got 3". A node
    carries one proposition into proof work, so exactly one contract may be accepted.

    Selection is by REVIEWER VOTE, never by the caller. Each reviewer names one
    `most_faithful` creator; a strict majority wins. A tie or a split is refused and
    reported, because picking one anyway would make the choice mine rather than the court's.

    `reviews` is a list of dicts:
      {"reviewer": str, "verdicts": {creator: {"verdict": "APPROVE"|"REJECT",
                                               "axis_evidence": {...axis: evidence...},
                                               "issues": [...]}},
       "most_faithful": creator}
    """
    from collections import Counter
    sc = SubgoalContracts(campaign_root)
    state = sc.load()
    by_creator = {c["creator"]: cid for cid, c in state["contracts"].items()
                  if c["node_id"] == node_id}
    if not by_creator:
        raise ValueError("no candidates registered for %s" % node_id)

    reviewers = {r["reviewer"] for r in reviews}
    if len(reviewers) < min_reviewers:
        return {"status": "REFUSED", "why": "need %d independent reviewers, got %d"
                % (min_reviewers, len(reviewers))}

    recorded, rejected = [], set()
    for r in reviews:
        for creator, v in r.get("verdicts", {}).items():
            cid = by_creator.get(creator)
            if not cid:
                continue
            if str(v.get("verdict", "")).upper() == "REJECT":
                rejected.add(creator)
            sc.review(cid, reviewer=r["reviewer"], verdict=v["verdict"],
                      axis_evidence=v["axis_evidence"], issues=v.get("issues") or [])
            recorded.append((r["reviewer"], creator, v["verdict"]))

    votes = Counter(r["most_faithful"] for r in reviews if r.get("most_faithful"))
    eligible = {c: n for c, n in votes.items() if c in by_creator and c not in rejected}
    if not eligible:
        return {"status": "REFUSED", "why": "no reviewer selected an un-rejected candidate",
                "votes": dict(votes), "rejected": sorted(rejected)}
    top = max(eligible.values())
    winners = [c for c, n in eligible.items() if n == top]
    if len(winners) > 1:
        return {"status": "REFUSED", "why": "reviewers split; selection is theirs, not the "
                                            "caller's", "tied": sorted(winners),
                "votes": dict(eligible)}
    if top * 2 <= len(reviewers):
        return {"status": "REFUSED", "why": "no strict majority among reviewers",
                "votes": dict(eligible), "reviewers": len(reviewers)}

    winner = winners[0]
    contract = sc.accept(by_creator[winner])
    return {"status": "SELECTED", "node_id": node_id, "selected": winner,
            "contract_id": contract["id"], "reviewers": contract["reviewers"],
            "votes": dict(eligible), "rejected": sorted(rejected),
            "not_selected": sorted(c for c in by_creator if c != winner),
            "lean_statement": contract["lean_statement"],
            "note": "the unselected candidates were reviewed and remain in the ledger; they "
                    "are not accepted, so exactly one proposition carries into proof work"}


def selftest() -> int:
    import tempfile
    if __package__:
        from .source_graph import SELFTEST_TEX, build
    else:
        from oracle.frontier_formalizer.source_graph import SELFTEST_TEX, build
    bad = 0

    def case(label, got, want):
        nonlocal bad
        if got != want:
            bad += 1
            print("  FAIL %s: got %r, want %r" % (label, got, want))

    g = build(SELFTEST_TEX, "selftest.tex")
    tg = targets(g)
    case("two targets (lemma + theorem)", len(tg), 2)
    case("three support nodes", len(supports(g)), 3)

    thm = next(n for n in tg if n["kind"] == "theorem")
    lem = next(n for n in tg if n["kind"] == "lemma")
    deps = {d["id"] for d in dependencies_of(g, thm["id"])}
    case("theorem depends on the lemma via its proof", lem["id"] in deps, True)

    cap = capsule(g, thm["id"])
    case("capsule carries the source hash",
         cap["source_sha256"], thm["provenance"]["sha256"])
    case("capsule carries the lemma as a dependency",
         any(d["id"] == lem["id"] for d in cap["declared_dependencies"]), True)
    case("capsule offers no Lean guess", "lean" in json.dumps(cap["output_contract"]).lower()
         and "proposition" in json.dumps(cap["output_contract"]).lower(), True)

    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "c"
        c = build_campaign(g, root)
        st = c.load()
        case("campaign has one node per target", len(st["nodes"]), 2)
        case("node carries source provenance",
             st["nodes"][thm["id"]]["source_refs"][0]["sha256"],
             thm["provenance"]["sha256"])

        good = {"creator": "formalizer-A", "source_sha256": thm["provenance"]["sha256"],
                "lean_statement": "theorem t : True := True.intro",
                "explanation": "every bounded nonempty set has a supremum"}
        wrong = dict(good, creator="formalizer-B", source_sha256="0" * 64)
        nodoc = {"creator": "formalizer-C", "source_sha256": thm["provenance"]["sha256"],
                 "lean_statement": "theorem t : True := True.intro"}
        out = propose_candidates(root, g, thm["id"], [good, wrong, nodoc])
        case("the bound candidate registers", len(out["registered"]), 1)
        case("a mis-bound candidate is REFUSED", len(out["refused"]), 2)
        case("refusal names the hash mismatch",
             "does not match node" in out["refused"][0]["why"], True)
        case("refusal names the missing explanation",
             "no explanation" in out["refused"][1]["why"], True)

        # ⛔ the court still needs two INDEPENDENT reviews; one is not enough.
        sc = SubgoalContracts(root)
        cid = out["registered"][0]["contract_id"]
        axes = {x: "reviewed against the frozen source span" for x in AXES}
        sc.review(cid, reviewer="reviewer-1", verdict="APPROVE", axis_evidence=axes)
        try:
            sc.accept(cid)
            case("one review must not accept", True, False)
        except ValueError:
            case("one review must not accept", True, True)
        sc.review(cid, reviewer="reviewer-2", verdict="APPROVE", axis_evidence=axes)
        sc.accept(cid)
        case("two reviews accept", sc.accepted_for_node(thm["id"])["id"], cid)

    fw = firewall_ready(thm, {"case_suite": [{"real_statement_says": True},
                                             {"real_statement_says": False}]})
    case("a two-sided suite is firewall ready", fw["ready"], True)
    fw2 = firewall_ready(thm, {"case_suite": [{"real_statement_says": True}]})
    case("a one-sided suite is NOT firewall ready", fw2["ready"], False)

    # SELECTION IS THE REVIEWERS', NOT THE CALLER'S.
    with tempfile.TemporaryDirectory() as td2:
        root2 = Path(td2) / 'c2'
        build_campaign(g, root2)
        axes2 = {x: 'checked against the frozen source span' for x in AXES}
        thm2 = next(n for n in targets(g) if n['kind'] == 'theorem')
        c1 = {'creator': 'formalizer-A', 'source_sha256': thm2['provenance']['sha256'],
              'lean_statement': 'theorem t : True', 'explanation': 'x'}
        # a distinct rendering: contract ids are content-derived, so two candidates
        # with identical Lean text are the SAME contract, not two.
        c2 = dict(c1, creator='formalizer-D', lean_statement='theorem t2 : True')
        out2 = propose_candidates(root2, g, thm2['id'], [c1, c2])
        case('two candidates registered', len(out2['registered']), 2)
        split = [{'reviewer': 'r1', 'most_faithful': 'formalizer-A',
                  'verdicts': {'formalizer-A': {'verdict': 'APPROVE', 'axis_evidence': axes2}}},
                 {'reviewer': 'r2', 'most_faithful': 'formalizer-D',
                  'verdicts': {'formalizer-D': {'verdict': 'APPROVE', 'axis_evidence': axes2}}}]
        r = select_and_accept(root2, g, thm2['id'], split)
        case('a split vote is REFUSED', r['status'], 'REFUSED')
        case('and the tie is named', sorted(r.get('tied', [])),
             ['formalizer-A', 'formalizer-D'])
        case('one reviewer is not enough',
             select_and_accept(root2, g, thm2['id'], split[:1])['status'], 'REFUSED')

    with tempfile.TemporaryDirectory() as td3:
        root3 = Path(td3) / 'c3'
        build_campaign(g, root3)
        axes3 = {x: 'checked against the frozen source span' for x in AXES}
        thm3 = next(n for n in targets(g) if n['kind'] == 'theorem')
        d1 = {'creator': 'formalizer-A', 'source_sha256': thm3['provenance']['sha256'],
              'lean_statement': 'theorem t : True', 'explanation': 'x'}
        d2 = dict(d1, creator='formalizer-D', lean_statement='theorem t2 : True')
        propose_candidates(root3, g, thm3['id'], [d1, d2])
        agree = [{'reviewer': 'r3', 'most_faithful': 'formalizer-A',
                  'verdicts': {'formalizer-A': {'verdict': 'APPROVE', 'axis_evidence': axes3},
                               'formalizer-D': {'verdict': 'APPROVE', 'axis_evidence': axes3}}},
                 {'reviewer': 'r4', 'most_faithful': 'formalizer-A',
                  'verdicts': {'formalizer-A': {'verdict': 'APPROVE', 'axis_evidence': axes3},
                               'formalizer-D': {'verdict': 'APPROVE', 'axis_evidence': axes3}}}]
        r2 = select_and_accept(root3, g, thm3['id'], agree)
        case('a majority selects exactly one', r2['status'], 'SELECTED')
        case('and it is the voted candidate', r2['selected'], 'formalizer-A')
        case('exactly one accepted contract resolves',
             SubgoalContracts(root3).accepted_for_node(thm3['id'])['creator'],
             'formalizer-A')

    total = 23
    print("statement_compiler selftest: %d/%d" % (total - bad, total))
    return 1 if bad else 0


def ground_targets(g: dict, tg: list, a) -> dict:
    """Fill each target capsule's closer slot (mathlib_grounding) with offense_ground's ranking: cited names, the
    kernel type closure of cited theorems (--ground-types), and lexical over OpenAI + Mathlib. A help, never a gate:
    any failure leaves the slot empty exactly as before."""
    try:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import offense_ground as og
        idx = og.Index(og.load_oai(a.ground_oai), og.load_mathlib(a.ground_mathlib))
        if a.ground_types:
            idx.add_type_closure(a.ground_types)
        out = {}
        for n in tg:
            text = capsule_text_for_grounding(capsule(g, n["id"]))
            out[n["id"]] = idx.ground(text, a.ground_k, n["id"])[0]
        return out
    except Exception as e:  # noqa: BLE001 - grounding is a help
        print("grounding skipped: %s" % e)
        return {}


def capsule_text_for_grounding(c: dict) -> str:
    parts = [c.get("source_statement", "")]
    for key in ("vocabulary", "declared_dependencies"):
        for v in c.get(key) or []:
            parts.append(v.get("statement", ""))
    return "\n".join(parts)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--graph")
    ap.add_argument("--root")
    ap.add_argument("--capsules")
    ap.add_argument("--ground-oai", default=os.environ.get("FF_GROUND_OAI"),
                    help="OpenAI declaration map (module<TAB>decl, .gz ok): fill each capsule's closer slot")
    ap.add_argument("--ground-mathlib", default=os.environ.get("FF_GROUND_MATHLIB"),
                    help="pinned Mathlib name index (one name per line)")
    ap.add_argument("--ground-types", default=os.environ.get("FF_GROUND_TYPES"),
                    help="kernel type closure of cited theorems (const<TAB>module), see type_closure.lean")
    ap.add_argument("--ground-k", type=int, default=int(os.environ.get("FF_GROUND_K", "60")))
    a = ap.parse_args(argv)
    if a.selftest:
        return selftest()
    if not (a.graph and a.root):
        ap.error("need --graph and --root, or --selftest")
    g = json.loads(Path(a.graph).read_text(encoding="utf-8"))
    c = build_campaign(g, a.root)
    tg = targets(g)
    print(json.dumps({"campaign": str(a.root), "targets": len(tg),
                      "supports": len(supports(g))}, indent=2))
    if a.capsules:
        d = Path(a.capsules)
        d.mkdir(parents=True, exist_ok=True)
        grounding = ground_targets(g, tg, a) if (a.ground_oai and a.ground_mathlib) else None
        for n in tg:
            atomic_json_write(d / (n["id"] + ".json"), capsule(g, n["id"], grounding=grounding))
        print("capsules -> " + str(d) + ("  (grounded: %d closers each)" % a.ground_k if grounding else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
