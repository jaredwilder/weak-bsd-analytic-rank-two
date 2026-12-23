"""Compose the deterministic formalizer estate before any model sees a task.

The reducer is not a larger gate.  Each routed tool must either transform the artifact, produce
mathematical/search context, discharge work, or sharpen an unresolved obligation.  The final
model capsule contains only residual invention; full tool transcripts remain in the receipt.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Callable

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from oracle.frontier_formalizer.core import atomic_json_write  # noqa: E402
from oracle.frontier_formalizer.finite_refuter import (  # noqa: E402
    find_fintype_var, parse_decl as parse_refuter_decl)
from oracle.frontier_formalizer.lean_output import diagnostics  # noqa: E402
from oracle.frontier_formalizer.llm_surface import enumerate_tools  # noqa: E402
from oracle.frontier_formalizer.sorry_dependency import declarations  # noqa: E402

SCHEMA = "oracle.frontier-formalizer.deterministic-reduction.v1"
CAPSULE_SCHEMA = "oracle.frontier-formalizer.residual-model-capsule.v1"


@dataclass(frozen=True)
class Route:
    stage: str
    role: str
    scope: str


# Every attested top-level capability has exactly one operational home.  This is intentionally
# explicit: adding a tool without deciding how its output feeds research makes --selftest fail.
ROUTES: dict[str, Route] = {
    "ablation_ledger.py": Route("measure", "cost/quality memory", "estate"),
    "binding_infer.py": Route("retrieve", "infer source-to-artifact bindings", "estate"),
    "canonical_demo.py": Route("calibrate", "three-outcome authority control", "release"),
    "citation_authors.py": Route("source", "recover cited mathematical actors", "problem"),
    "completeness_court.py": Route("source", "find uncovered source claims", "multi-artifact"),
    "control_generator.py": Route("attack", "generate kernel-proved anti-vacuity controls", "artifact"),
    "corpus_regress.py": Route("release", "detect estate regressions", "release"),
    "db_page_crosscheck.py": Route("source", "cross-check database and source page", "estate"),
    "def_drift.py": Route("retrieve", "find definition drift and reusable siblings", "estate"),
    "degenerate_probe.py": Route("attack", "instantiate boundary and degenerate cases", "artifact"),
    "deterministic_reducer.py": Route("orchestrate", "compose deterministic work into model residue", "pipeline"),
    "entry_ingest.py": Route("source", "extract frozen question and resolution", "source-html"),
    "equivalence_court.py": Route("retrieve", "discover and prove equivalent renderings", "multi-artifact"),
    "finite_refuter.py": Route("attack", "search finite countermodels", "declaration"),
    "formalize_pipeline.py": Route("orchestrate", "execute the live source-to-kernel loop", "pipeline"),
    "house_style.py": Route("assemble", "recover missing authored structure", "artifact"),
    "hypothesis_minimize.py": Route("attack", "remove or weaken unnecessary hypotheses", "artifact"),
    "import_minimize.py": Route("compress", "minimize imports after elaboration", "artifact"),
    "instance_check.py": Route("retrieve", "prove cross-artifact named instances", "estate"),
    "lean_error_triage.py": Route("repair", "convert compiler output to a repair route", "diagnostic"),
    "lean_gate.py": Route("schedule", "bound shared kernel concurrency", "infrastructure"),
    "lemma_library.py": Route("retrieve", "harvest and rank reusable verified lemmas", "artifact"),
    "llm_surface.py": Route("measure", "measure irreducible model surface", "estate"),
    "mathlib_imports.py": Route("retrieve", "resolve declarations to minimal Mathlib imports", "diagnostic"),
    "mathlib_renames.py": Route("repair", "resolve obsolete or invented identifiers", "diagnostic"),
    "model_action_ledger.py": Route("measure", "record model economics and state delta", "model-boundary"),
    "numeral_fidelity.py": Route("source", "compare every source numeral", "source-artifact"),
    "proof_first_pass.py": Route("prove", "close proof residue with stock tactics", "artifact"),
    "quality_vector.py": Route("measure", "quantify artifact improvement", "artifact"),
    "quantifier_diff.py": Route("source", "compare source and Lean binder structure", "source-artifact"),
    "release_court.py": Route("release", "certify the complete deterministic estate", "release"),
    "resolution_direction.py": Route("source", "separate question from positive/negative resolution", "problem"),
    "shape_templates.py": Route("retrieve", "supply verified statement-shape templates", "estate"),
    "sorry_dependency.py": Route("prove", "classify proved, assumed, and derived declarations", "artifact"),
    "source_graph.py": Route("source", "compile raw mathematics into byte-bound nodes", "source-raw"),
    "standing_assumptions.py": Route("source", "recover prose-scoped hypotheses", "source-artifact"),
    "statement_compiler.py": Route("assemble", "emit source-bound statement capsules", "graph"),
    "target_rank.py": Route("select", "rank high-leverage research targets", "estate"),
    "targets_join.py": Route("select", "emit formalized open targets", "estate"),
    "trap_lint.py": Route("attack", "detect known semantic misformalizations", "artifact"),
    "triviality_probe.py": Route("attack", "rediscover claims without their proof residue", "artifact"),
    "work_queue.py": Route("select", "construct a diverse measured work queue", "estate"),
    # 2026-10-05: 64 attested tools had no declared home (the selftest was red); each placed from its own docstring.
    # Frontier Formalizer session fd38a859 (10-02..04):
    "premise_fuse.py": Route("retrieve", "fused premise ranking: statement + name + similar-proof kNN", "goal"),
    "premise_select.py": Route("retrieve", "type-directed premise ranking (the statement signal)", "goal"),
    "specialize.py": Route("attack", "instantiate a stuck forall at small cases: counterexample or threshold", "goal"),
    "generalize.py": Route("select", "anti-unify proved cases into a forall conjecture", "goal"),
    "subgoal_stub.py": Route("assemble", "split a monolithic proof into separately compilable stubs", "artifact"),
    "tactic_alias.py": Route("repair", "rewrite retired tactic names at tactic positions", "diagnostic"),
    "narrow_imports.py": Route("compress", "replace import Mathlib by the modules the proof uses", "artifact"),
    "blueprint.py": Route("measure", "declaration dependency graph of a campaign", "multi-artifact"),
    "compile_repair.py": Route("repair", "repair a failed compile from local indexes, no model", "artifact"),
    # source fidelity
    "ambiguity_map.py": Route("source", "count inequivalent kernel readings of one English claim", "problem"),
    "binder_fidelity.py": Route("source", "diff quantifier ranges and bounds, English vs Lean", "source-artifact"),
    "polarity_parity.py": Route("source", "diff polarity, relation direction and quantifier order", "source-artifact"),
    "type_fidelity.py": Route("source", "match the Lean ambient type to the source's", "source-artifact"),
    "source_ir.py": Route("source", "freeze the English into an IR before any Lean match", "source-raw"),
    "freeze_source.py": Route("source", "freeze an arbitrary statement into a byte-exact source graph", "source-raw"),
    "faithfulness_court.py": Route("source", "blind bulk check that the Lean says what the English says", "multi-artifact"),
    "blade_b20_status.py": Route("source", "detect live-status drift of the frozen source", "problem"),
    # semantic blades and attacks
    "blades_ast.py": Route("attack", "Lean-AST lint + boundary/vacuity attack (B01-B12, B26, B28, B29)", "artifact"),
    "blades_ir.py": Route("attack", "source-scope blades, frozen IR vs Lean (B13-B19, B21-B23, B25, B30, B32)",
                          "source-artifact"),
    "blades_model.py": Route("attack", "model invariants, object coherence, mutation generator", "artifact"),
    "blade_ast_batch.py": Route("retrieve", "harvest Lean ASTs so blades_ast runs on real syntax", "multi-artifact"),
    "blade_b31_trust.py": Route("attack", "trust boundary: 'compiles' is not 'means'", "artifact"),
    "blade_b33_transfer.py": Route("attack", "domain-transfer certificate (B33, B27)", "artifact"),
    "blade_gate.py": Route("orchestrate", "run every semantic blade as one verdict", "artifact"),
    "blade_regress.py": Route("release", "historical regression run of the blades standard", "release"),
    "vacuity_gate.py": Route("attack", "prove the statement is not vacuous", "artifact"),
    "witness_certificate.py": Route("attack", "kernel witnesses both ways: not secretly true, not secretly false",
                                    "artifact"),
    "nat_arithmetic_trap.py": Route("attack", "find natural subtraction/division tautologies", "artifact"),
    # the offense set (12-23): the Formalizer attacks a live whole-proof campaign from its kernel logs and shot files
    "offense_front.py": Route("attack", "every proof line's open obligations at once, with true head sizes", "campaign"),
    "offense_bank.py": Route("retrieve", "every past close as (kernel goal, replacing text), nearest precedents", "campaign"),
    "offense_ground.py": Route("retrieve", "ground a capsule's closers in the declaration map and Mathlib", "goal"),
    "offense_graft.py": Route("attack", "apply another line's step to this head and write the shot", "campaign"),
    "offense_owner.py": Route("measure", "place each open goal in its declaration; owed, dead, unprinted; unmask", "campaign"),
    "offense_tail.py": Route("attack", "close unnamed lemma-tail goals from their hypotheses; closing ladder", "campaign"),
    "offense_advance.py": Route("orchestrate", "advance a proof line: tail + graft in one shot, fired and judged", "campaign"),
    "offense_names.py": Route("repair", "name truth: an unknown library name is MOVED, NEAR or NOWHERE in the declaration map", "campaign"),
    "offense_needs.py": Route("measure", "what the campaign still needs: goals across best states, common wall, missing library results", "campaign"),
    "offense_probe.py": Route("calibrate", "a small Lean file asked of the campaign's own kernel, read per declaration", "campaign"),
    "offense_hoist.py": Route("compress", "a goal owed at several places under a case split is stated once above the split", "campaign"),
    "offense_suite.py": Route("calibrate", "the offense set as one unit: every selftest, every route, the kernel fact", "release"),
    "offense_golden.py": Route("calibrate", "the offense set against real kernel logs with recorded answers", "release"),
    "offense_lift.py": Route("assemble", "every open goal of a head written by the kernel as a standalone theorem statement", "campaign"),
    "offense_errors.py": Route("measure", "every kernel error that is not an open goal as structured data; a campaign's most repeated walls", "campaign"),
    "offense_carve.py": Route("repair", "carve: a block inside a big proof moved into its own lemma by a fixed rule, statement written by the kernel", "campaign"),
    "offense_gate.py": Route("repair", "one pre-fire command: identical shot, missing name, known wall, known-broken declaration; where a shot becomes new", "campaign"),
    "offense_fire.py": Route("prove", "place, fire and judge a shot against its base by obligation", "campaign"),
    "laundering_lint.py": Route("attack", "catch theorems made to compile by evacuating their mathematics", "artifact"),
    "index_cheat_audit.py": Route("attack", "convict the five ways to fake an index theorem", "artifact"),
    "control_audit.py": Route("attack", "reject a control that cannot see its own error", "artifact"),
    "mutation_kill.py": Route("measure", "corpus mutation kill-rate", "estate"),
    "self_audit.py": Route("attack", "hammer our own certified conjectures both directions", "estate"),
    "calibration_gate.py": Route("calibrate", "make underclaiming as costly as overclaiming", "release"),
    "release_triviality_gate.py": Route("release", "triviality + degeneracy probes over a release list", "release"),
    # repair and assembly
    "sanitize.py": Route("repair", "mechanical fixes a prompt should never carry", "artifact"),
    "pre_lean.py": Route("repair", "enforce formatting rules in code before elaboration", "artifact"),
    "import_audit.py": Route("repair", "test every import against real Mathlib, repair the dead", "estate"),
    "defect_repair.py": Route("repair", "close a defect and keep the artifact", "artifact"),
    "demote_failed_proofs.py": Route("repair", "replace a rejected proof by sorry and record the lost control",
                                     "artifact"),
    "spec_split.py": Route("assemble", "split specification from controls", "artifact"),
    "bridge_synth.py": Route("prove", "synthesize the iff between two renderings", "multi-artifact"),
    "equivalence_forge.py": Route("prove", "two independent formalizations, kernel-proved equivalent",
                                  "multi-artifact"),
    "implication_graph.py": Route("prove", "kernel-certified implication edges between open problems", "estate"),
    "free_tiers.py": Route("prove", "refute then hammer; only survivors reach a model", "estate"),
    "pair_sweep.py": Route("prove", "all-pairs refute-then-hammer on a many-core box", "estate"),
    "court_to_blade.py": Route("calibrate", "compile model findings into $0 blades", "estate"),
    "failure_census.py": Route("measure", "every compile failure grouped by cause", "estate"),
    "filter_verified.py": Route("release", "compile one at a time, keep what the kernel accepts", "release"),
    "package_release.py": Route("release", "emit a Lake project of compiling artifacts only", "release"),
    "toolchain_check.py": Route("schedule", "verify the live Lean backend matches recorded revisions", "infrastructure"),
    "encoding_guard.py": Route("schedule", "refuse subprocess decoding without a pinned encoding", "infrastructure"),
    "lean_daemon.py": Route("schedule", "resident Mathlib elaboration over LSP", "infrastructure"),
    "lean_batch_client.py": Route("schedule", "resident native elaborator client (batchd)", "infrastructure"),
    # pipelines
    "assembly.py": Route("orchestrate", "one door over every formalizer blade, loop until fixed point", "pipeline"),
    "factory.py": Route("orchestrate", "elaborate, classify, cheapest fix, repeat", "pipeline"),
    "line.py": Route("orchestrate", "problem in, certified Lean statement out, six stages", "pipeline"),
    "campaign.py": Route("orchestrate", "ingest, formalize, check, compile, repair, manifest at scale", "pipeline"),
    "daemon.py": Route("orchestrate", "unattended certified-mathematics loop", "pipeline"),
    "pilot.py": Route("orchestrate", "five-statement pilot with no dangling obligations", "pipeline"),
    # model-boundary tools: a model PROPOSES, the deterministic stages above decide
    "erdos_formalize.py": Route("assemble", "one model call per Erdos problem, then the deterministic stages",
                                "model-boundary"),
    "moonshot.py": Route("assemble", "cold-formalize a named deep theorem; honest refusal scores", "model-boundary"),
    "proof_repair.py": Route("repair", "model repair fenced away from the mathematics", "model-boundary"),
    "two_step_forge.py": Route("assemble", "definitions first, then the theorem", "model-boundary"),
}


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _tail(text: str, lines: int = 18) -> str:
    return "\n".join((text or "").strip().splitlines()[-lines:])


def _json_from_output(text: str):
    text = (text or "").strip()
    for start in (text.find("{"), text.find("[")):
        if start >= 0:
            try:
                return json.loads(text[start:])
            except ValueError:
                pass
    return None


class Reducer:
    def __init__(self, *, out: Path, source: Path | None, graph: Path | None,
                 artifact: Path | None, problem_id: str | None, seconds: float):
        self.out = out
        self.source = source
        self.graph = graph
        self.artifact = artifact
        self.problem_id = problem_id
        self.seconds = seconds
        self.records: list[dict] = []
        self.context: dict[str, object] = {}
        self.residual: list[dict] = []
        self.out.mkdir(parents=True, exist_ok=True)
        (self.out / "tools").mkdir(exist_ok=True)

    def run(self, tool: str, args: list[str], *, purpose: str, timeout: float | None = None,
            parser: Callable[[str], object] | None = None) -> dict:
        command = [sys.executable, str(HERE / tool), *map(str, args)]
        started = time.time()
        try:
            proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                                  timeout=timeout or self.seconds)
            output = (proc.stdout or "") + (proc.stderr or "")
            status = "PASS" if proc.returncode == 0 else "BLOCKED" if proc.returncode == 3 else "FINDING"
            code = proc.returncode
        except subprocess.TimeoutExpired as exc:
            output = (exc.stdout or "") + (exc.stderr or "")
            status, code = "BLOCKED", 3
        except OSError as exc:
            output, status, code = str(exc), "BLOCKED", 3
        parsed = parser(output) if parser else _json_from_output(output)
        record = {"tool": tool, "stage": ROUTES[tool].stage, "role": ROUTES[tool].role,
                  "purpose": purpose, "status": status, "returncode": code,
                  "seconds": round(time.time() - started, 3), "command": command,
                  "output_tail": _tail(output), "parsed": parsed}
        self.records.append(record)
        atomic_json_write(self.out / "tools" / (tool.removesuffix(".py") + ".json"), record)
        return record

    def add_residual(self, kind: str, tool: str, summary: str, *, data=None):
        if data is not None:
            encoded = json.dumps(data, ensure_ascii=False)
            if len(encoded) > 3000:
                data = {"full_receipt": "tools/%s.json" % tool.removesuffix(".py"),
                        "bytes_not_sent_to_model": len(encoded.encode("utf-8"))}
        self.residual.append({"kind": kind, "produced_by": tool, "summary": summary,
                              "data": data})

    def source_phase(self):
        if self.source and self.source.suffix.lower() in {".html", ".htm"}:
            rec = self.run("entry_ingest.py", [str(self.source)],
                           purpose="extract byte-bound question/resolution nodes")
            self.context["entry_graph"] = rec.get("parsed")
        if self.source and not self.graph:
            generated = self.out / "source-graph.json"
            rec = self.run("source_graph.py", ["--in", str(self.source), "--out", str(generated)],
                           purpose="compile raw mathematics into a provenance graph")
            if generated.exists():
                self.graph = generated
                self.context["source_graph"] = json.loads(generated.read_text(encoding="utf-8"))
            elif rec["status"] != "PASS":
                self.add_residual("SOURCE_GRAPH", "source_graph.py", rec["output_tail"])
        if self.graph and self.graph.exists():
            graph_data = json.loads(self.graph.read_text(encoding="utf-8"))
            self.context["source_graph"] = graph_data
            if "source" in graph_data and "edges" in graph_data:
                caps = self.out / "statement-capsules"
                campaign = self.out / "statement-campaign"
                ground = []
                for flag, env in (("--ground-oai", "FF_GROUND_OAI"), ("--ground-mathlib", "FF_GROUND_MATHLIB"),
                                  ("--ground-types", "FF_GROUND_TYPES"), ("--ground-k", "FF_GROUND_K")):
                    if os.environ.get(env):
                        ground += [flag, os.environ[env]]
                self.run("statement_compiler.py",
                         ["--graph", str(self.graph), "--root", str(campaign),
                          "--capsules", str(caps)] + ground,
                         purpose="turn graph nodes into source-bound proposition capsules"
                                 + (", each grounded with its closers" if ground else ""))
            else:
                # Erdos entry graphs are already frozen question/resolution slices, not WO-1
                # paper graphs. Assemble their exact text directly; do not make a model rewrite it.
                nodes = graph_data.get("nodes") or []
                frozen_text = "\n\n".join(
                    "[%s:%s]\n%s" % (n.get("id"), n.get("kind"), n.get("text", ""))
                    for n in nodes)
                frozen = self.out / "frozen-source.txt"
                frozen.write_text(frozen_text + "\n", encoding="utf-8")
                if not self.source:
                    self.source = frozen
                capsules = [{"node_id": n.get("id"), "kind": n.get("kind"),
                             "source_text": n.get("text"),
                             "source_sha256": (n.get("provenance") or {}).get("sha256")}
                            for n in nodes]
                atomic_json_write(self.out / "entry-statement-capsules.json", capsules)
                self.context["entry_statement_capsules"] = capsules
        if self.problem_id:
            for tool, args, purpose in (
                ("citation_authors.py", [self.problem_id, "--json"], "recover cited actors"),
                ("resolution_direction.py", [self.problem_id, "--json"], "separate question and resolution"),
            ):
                self.run(tool, args, purpose=purpose, timeout=120)

    def source_artifact_phase(self):
        if not (self.source and self.artifact):
            return
        for tool, args, purpose in (
            ("numeral_fidelity.py", ["--source", str(self.source), "--artifact", str(self.artifact),
                                      "--json", "--quiet"], "remove numeral comparison from model review"),
            ("quantifier_diff.py", ["--source", str(self.source), "--artifact", str(self.artifact),
                                    "--json", "--quiet"], "remove binder-shape comparison from model review"),
            ("standing_assumptions.py", ["--source", str(self.source), "--artifact", str(self.artifact),
                                         "--quiet"], "recover prose-scoped assumptions"),
        ):
            rec = self.run(tool, args, purpose=purpose)
            if rec["status"] != "PASS":
                self.add_residual("SOURCE_ALIGNMENT", tool, rec["output_tail"], data=rec.get("parsed"))

    def artifact_phase(self):
        if not self.artifact:
            source_capsules = self.context.get("entry_statement_capsules")
            if source_capsules:
                self.add_residual(
                    "STATEMENT_AUTHORSHIP", "deterministic_reducer.py",
                    "Author the first Lean artifact for the frozen source capsules; deterministic source work is complete.",
                    data={"source_capsules": source_capsules})
            return
        art = str(self.artifact)
        # Fast structural and semantic work runs before any compile-expensive attacks.
        for tool, args, purpose in (
            ("house_style.py", [art], "assemble source quote/category/control structure"),
            ("trap_lint.py", [art], "attack known semantic misformalizations"),
            ("quality_vector.py", [art, "--json"], "measure the artifact without a model"),
        ):
            rec = self.run(tool, args, purpose=purpose, timeout=120)
            if rec["status"] != "PASS":
                self.add_residual("ARTIFACT_FINDING", tool, rec["output_tail"], data=rec.get("parsed"))

        # Kernel authority speaks once up front. Its coded diagnostics drive retrieval/repair.
        bridge = ROOT / "oracle/kbk/engine/lean_bridge.py"
        started = time.time()
        proc = subprocess.run([sys.executable, str(bridge), "--file", art,
                               "--seconds", str(self.seconds)], cwd=ROOT, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=self.seconds + 60)
        output = (proc.stdout or "") + (proc.stderr or "")
        parsed = _json_from_output(output) or {}
        kernel = {"tool": "lean_bridge.py", "stage": "prove", "role": "kernel elaboration and footprint",
                  "status": "PASS" if parsed.get("exitCode") == 0 else
                            "BLOCKED" if parsed.get("status") == "NO_KERNEL_BACKEND" else "FINDING",
                  "returncode": proc.returncode, "seconds": round(time.time() - started, 3),
                  "command": [sys.executable, str(bridge), "--file", art],
                  "output_tail": _tail(output), "parsed": parsed}
        self.records.append(kernel)
        atomic_json_write(self.out / "tools/lean_bridge.json", kernel)
        for error in parsed.get("errors") or []:
            ds = diagnostics(error)
            datum = {"line": ds[0].line, "column": ds[0].column,
                     "code": ds[0].code} if ds else None
            self.add_residual("LEAN_DIAGNOSTIC", "lean_bridge.py", error, data=datum)
            self.run("lean_error_triage.py", ["--message", error],
                     purpose="route one coded Lean error", timeout=60)
            unknown = re.search(r"Unknown (?:identifier|constant) [`']([^`']+)", error)
            if unknown:
                name = unknown.group(1)
                self.run("mathlib_renames.py", ["--explain", name],
                         purpose="resolve an unknown Lean name", timeout=90)
                self.run("mathlib_imports.py", ["--for", name],
                         purpose="find the declaration's import", timeout=90)

        # These tools actively reduce proof and statement search. Each receives the same frozen
        # artifact; their independent findings are joined into one residual, not separate prompts.
        json_out = lambda name: str(self.out / "tools" / (name + "-native.json"))
        int_seconds = str(max(1, int(self.seconds)))
        expensive = (
            ("degenerate_probe.py", ["--file", art, "--seconds", int_seconds,
                                     "--json", json_out("degenerate_probe")], "try boundary instances"),
            ("triviality_probe.py", ["--file", art, "--seconds", int_seconds,
                                     "--json", json_out("triviality_probe")], "rediscover claims without proof residue"),
            ("hypothesis_minimize.py", ["--file", art, "--seconds", int_seconds,
                                        "--json", json_out("hypothesis_minimize")], "delete/weaken hypotheses"),
            ("control_generator.py", ["--file", art, "--budget", str(self.seconds),
                                      "--per-compile", str(min(self.seconds, 300)),
                                      "--json", json_out("control_generator")], "generate kernel-surviving controls"),
            ("proof_first_pass.py", ["--file", art, "--budget", str(self.seconds),
                                     "--per-file", str(self.seconds),
                                     "--json", json_out("proof_first_pass")], "close all stock-tactic proof residue"),
            ("sorry_dependency.py", [art, "--seconds", str(self.seconds),
                                     "--json", json_out("sorry_dependency")], "classify proof provenance"),
        )
        for tool, args, purpose in expensive:
            rec = self.run(tool, args, purpose=purpose, timeout=self.seconds + 60)
            native = Path(json_out(tool.removesuffix(".py")))
            if native.exists():
                try:
                    rec["native_result"] = json.loads(native.read_text(encoding="utf-8"))
                except ValueError:
                    pass
            # A successful attack can still produce useful candidates, so its compact parsed
            # result enters context; only unresolved/failing results enter the model residual.
            product = rec.get("native_result") or rec.get("parsed")
            # Passing bookkeeping does not belong in the prompt. Keep only products that can
            # alter the next mathematical move.
            if tool == "control_generator.py" and product:
                rows = product if isinstance(product, list) else [product]
                if any(row.get("proved") for row in rows if isinstance(row, dict)):
                    self.context["generated_controls"] = {
                        "receipt": "tools/control_generator-native.json",
                        "proved": sum(len(row.get("proved") or []) for row in rows
                                      if isinstance(row, dict))}
            elif tool == "proof_first_pass.py" and product:
                rows = product if isinstance(product, list) else [product]
                if any(row.get("closed") for row in rows if isinstance(row, dict)):
                    self.context["closed_proof_residue"] = {
                        "receipt": "tools/proof_first_pass-native.json"}
            elif tool == "sorry_dependency.py" and product:
                rows = product if isinstance(product, list) else [product]
                unresolved = [d for row in rows if isinstance(row, dict)
                              for d in row.get("declarations", [])
                              if d.get("status") != "PROVED"]
                if unresolved:
                    self.context["unproved_declarations"] = unresolved[:12]
            if rec["status"] in {"FINDING", "BLOCKED"}:
                self.add_residual("DETERMINISTIC_RESIDUE", tool, rec["output_tail"],
                                  data=rec.get("native_result") or rec.get("parsed"))

        # Retrieval/compression consumes the artifact after the attacks have characterized it.
        lemmas = self.run("lemma_library.py",
                          ["--search", self._goal_query(), "--limit", "12", "--json"],
                          purpose="retrieve verified lemma candidates", timeout=120)
        if lemmas.get("parsed"):
            self.context["lemma_candidates"] = lemmas["parsed"]
        self.run("import_minimize.py", ["--file", art, "--timeout", str(min(self.seconds, 300)),
                                       "--budget", str(self.seconds)],
                 purpose="remove import search from the model", timeout=self.seconds + 60)

        # Finite refutation is declaration-scoped. It refuses unsupported shapes safely.
        body = self.artifact.read_text(encoding="utf-8", errors="replace")
        named = [d.get("name") for d in declarations(body)
                 if d.get("kind") in {"theorem", "lemma"} and d.get("name")]
        for name in named[:8]:
            try:
                parsed_decl = parse_refuter_decl(body, name)
                eligible = find_fintype_var(parsed_decl["binders"]) is not None
            except ValueError:
                eligible = False
            if not eligible:
                self.context.setdefault("finite_refuter_not_applicable", []).append(name)
                continue
            rec = self.run("finite_refuter.py", ["--file", art, "--decl", name,
                                                 "--max-n", "4", "--seconds", str(self.seconds),
                                                 "--json"],
                           purpose="search a finite countermodel for " + name,
                           timeout=self.seconds + 60)
            self.context.setdefault("finite_refuter", []).append(rec.get("parsed") or rec["output_tail"])

    def estate_phase(self):
        # Estate-wide outputs are research priors. They run only when explicitly requested;
        # per-problem reduction consumes their durable caches rather than recomputing the corpus.
        estate = (
            ("target_rank.py", ["--json"], "rank the next high-information targets"),
            ("work_queue.py", ["--json", "--out", str(self.out / "work-queue.json")], "build a diverse queue"),
            ("binding_infer.py", ["--corpus", "--json", str(self.out / "bindings.json")], "infer artifact bindings"),
            ("def_drift.py", ["--corpus", "--json", str(self.out / "definition-drift.json")], "find definition drift"),
            ("instance_check.py", ["--scan", "--json", str(self.out / "instances.json")], "find named cross-instances"),
            ("shape_templates.py", ["--cluster", "--json"], "cluster reusable statement shapes"),
            ("lemma_library.py", ["--index"], "rebuild verified lemma memory"),
            ("mathlib_imports.py", ["--build"], "build declaration/import memory"),
            ("mathlib_renames.py", ["--build"], "build rename memory"),
            ("db_page_crosscheck.py", ["--json"], "cross-check frozen source database"),
            ("llm_surface.py", ["--report", "--json", str(self.out / "llm-surface.json")], "measure model residue"),
            ("ablation_ledger.py", ["--report"], "load measured cost/quality curve"),
        )
        for tool, args, purpose in estate:
            self.run(tool, args, purpose=purpose, timeout=max(self.seconds, 300))

    def campaign_phase(self, campaign: Path, hours: float = 6.0):
        """A live whole-proof campaign (a folder of shots and their kernel logs) is reduced by the offense set: what
        every proof line still owes, read from the kernel's own prints, becomes the residual. Each distinct open goal
        is one residual obligation, with the lines that carry it; a library result a stopped line cites that the
        library does not hold is one too. Nothing here is a model's reading of the proof."""
        needs_dir = self.out / ("campaign-needs-%s" % time.strftime("%Y%m%dT%H%M%S"))
        rec = self.run("offense_needs.py", ["needs", "--root", str(campaign), "--window-h", str(hours), "--out", str(needs_dir)],
                       purpose="what the campaign still needs, from the kernel's prints", timeout=max(self.seconds, 300),
                       parser=lambda text: {"tail": text.strip().splitlines()[:3]})
        path = needs_dir / "NEEDS.json"
        if rec["status"] != "PASS" or not path.exists():
            self.add_residual("campaign-unreadable", "offense_needs.py", "the campaign folder could not be read: " + rec["output_tail"][-300:])
            return
        needs = json.loads(path.read_text(encoding="utf-8"))
        self.context["campaign"] = {"folder": str(campaign), "lines": needs["states"], "obligations": needs["obligations"],
                                    "distinct_goals": len(needs["needs"]), "receipt": str(path)}
        for n in needs["needs"]:
            self.add_residual("campaign-need", "offense_needs.py",
                              "%s%s: %s" % ("COMMON WALL" if n["common"] else "line " + ",".join(n["lines"]),
                                            " x%d" % n["obligations"] if n["obligations"] > 1 else "", n["goal"][:400]),
                              data={"names": n["names"], "shared_hypotheses": n.get("shared_hyps", [])[-14:],
                                    "copies": [{"lines": v["lines"], "only_here": v["only_here"][:6]} for v in n.get("variants", [])]})
        for m in needs["missing"]:
            self.add_residual("library-result-missing", "offense_needs.py",
                              "cited by stopped line(s) %s, held nowhere in the library: %s" % (",".join(m["lines"]), m["name"]))

    def _goal_query(self) -> str:
        if self.graph and self.graph.exists():
            g = json.loads(self.graph.read_text(encoding="utf-8"))
            texts = [str(n.get("statement") or n.get("text") or "") for n in g.get("nodes", [])]
            if texts:
                return " ".join(texts)[:1200]
        if self.source:
            return self.source.read_text(encoding="utf-8", errors="replace")[:1200]
        if self.artifact:
            body = self.artifact.read_text(encoding="utf-8", errors="replace")
            ds = declarations(body)
            return " ".join(str(d.get("name") or "") for d in ds)[:1200]
        return "formalization"

    def capsule(self) -> dict:
        frozen = {}
        for name, path in (("source", self.source), ("graph", self.graph), ("artifact", self.artifact)):
            if path and path.exists():
                frozen[name] = {"path": str(path), "sha256": _sha(path), "bytes": path.stat().st_size}
        # The model receives no passing transcript and no selftest chatter. It gets frozen inputs,
        # the joined unresolved frontier, and compact products that can actually change its move.
        compact_context = {}
        for key, value in self.context.items():
            if key == "source_graph" and "entry_statement_capsules" in self.context:
                continue
            if value is not None:
                encoded = json.dumps(value, ensure_ascii=False)
                compact_context[key] = value if len(encoded) <= 5000 else {"receipt": "tools/%s.json" % key}
        return {"schema": CAPSULE_SCHEMA, "frozen": frozen,
                "deterministic_tools_run": len(self.records),
                "residual_obligations": self.residual,
                "deterministic_products": compact_context,
                "model_job": {
                    "instruction": "Work only on residual_obligations; do not redo discharged deterministic work.",
                    "allowed": ["invent a faithful Lean statement", "invent a missing lemma",
                                "write proof residue stock automation could not close",
                                "judge semantic faithfulness where deterministic comparisons stop"],
                    "forbidden": ["change frozen source", "silently weaken a claim",
                                  "claim kernel authority", "repeat a passing deterministic check"],
                }}

    def finish(self) -> dict:
        capsule = self.capsule()
        atomic_json_write(self.out / "MODEL-RESIDUAL.json", capsule)
        input_bytes = sum(x["bytes"] for x in capsule["frozen"].values())
        capsule_bytes = len(json.dumps(capsule, ensure_ascii=False).encode("utf-8"))
        counts = {s: sum(r["status"] == s for r in self.records)
                  for s in ("PASS", "FINDING", "BLOCKED")}
        receipt = {"schema": SCHEMA, "counts": counts, "tools_run": len(self.records),
                   "residual_obligations": len(self.residual), "frozen_input_bytes": input_bytes,
                   "model_capsule_bytes": capsule_bytes,
                   "model_surface_ratio": round(capsule_bytes / input_bytes, 4) if input_bytes else None,
                   "records": self.records, "routes": {k: vars(v) for k, v in ROUTES.items()}}
        atomic_json_write(self.out / "REDUCTION-RECEIPT.json", receipt)
        return receipt


def selftest() -> int:
    discovered = {t["name"] for t in enumerate_tools() if t["has_selftest"]}
    routed = set(ROUTES)
    checks = [
        ("every attested tool is routed", discovered == routed),
        ("no imaginary tool is routed", routed == discovered),
        ("tools do work, not generic gating", all(r.role and r.role != "gate" for r in ROUTES.values())),
        ("model boundary is explicit", ROUTES["model_action_ledger.py"].scope == "model-boundary"),
        ("finite refutation is an attack", ROUTES["finite_refuter.py"].stage == "attack"),
    ]
    for name, ok in checks:
        print("%s  %s" % ("PASS" if ok else "FAIL", name))
        if not ok and name.startswith("every"):
            print("  missing routes:", sorted(discovered - routed))
            print("  stale routes:", sorted(routed - discovered))
    print("%d/%d" % (sum(ok for _, ok in checks), len(checks)))
    return 0 if all(ok for _, ok in checks) else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--source")
    ap.add_argument("--graph")
    ap.add_argument("--artifact")
    ap.add_argument("--problem-id")
    ap.add_argument("--out", required=False)
    ap.add_argument("--seconds", type=float, default=300.0)
    ap.add_argument("--estate", action="store_true")
    ap.add_argument("--campaign", help="a whole-proof campaign folder (shots + kernel logs): its open needs become the residual")
    ap.add_argument("--campaign-hours", type=float, default=6.0, help="how far back a proof line's head may be")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args(argv)
    if args.selftest:
        return selftest()
    if not args.out:
        ap.error("--out is required")
    reducer = Reducer(out=Path(args.out), source=Path(args.source) if args.source else None,
                      graph=Path(args.graph) if args.graph else None,
                      artifact=Path(args.artifact) if args.artifact else None,
                      problem_id=args.problem_id, seconds=args.seconds)
    if args.estate:
        reducer.estate_phase()
    if args.campaign:
        reducer.campaign_phase(Path(args.campaign), args.campaign_hours)
    reducer.source_phase()
    reducer.source_artifact_phase()
    reducer.artifact_phase()
    receipt = reducer.finish()
    print(json.dumps({k: receipt[k] for k in ("counts", "tools_run", "residual_obligations",
                                               "frozen_input_bytes", "model_capsule_bytes",
                                               "model_surface_ratio")}, indent=2))
    return 3 if receipt["counts"]["BLOCKED"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
