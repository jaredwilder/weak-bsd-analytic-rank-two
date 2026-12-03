#!/usr/bin/env python3
"""Read-only Stage 2 Pass 4: audit original multi-agent Lean replay receipts.

Examines exact source bytes, SHA-256 manifests, historic .replay.log files,
named #print axioms entries, and module counts. DOES NOT recompile Lean.
This script generates release-level and endpoint-level CSV ledgers.
"""
import argparse
import csv
import hashlib
import json
import os
import re
from pathlib import Path

RELEASES = [
    ("H1", "FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855", "GZ/height geometry; full BSD open"),
    ("H2", "FULL_BSD_DIAGONAL_HEIGHT_20261202_1922", "Height all-point exceptional cases; full BSD open"),
    ("H3", "FULL_BSD_NERON_TATE_20261202_1928", "Native canonical height / pairing; full BSD open"),
    ("H4", "FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937", "Height Northcott, definiteness; full BSD open"),
    ("H5", "FULL_BSD_NERON_TATE_GZ_NORMALIZED_20261202_1948", "GZ normalized height on K31 E2605; full BSD open"),
    ("E34", "GPT6_E34_LOCAL2_TRUE_REDUCTION_20261202_2038", "Native E34 continuation; central zero/order2 open"),
    ("KF", "GPT62_GALOIS_FROB_CLOSE_20261202", "Actual Kummer/Frobenius; global Selmer/BSD open"),
    ("CM71", "GPT6_MORNING_SELMER_P3_CM71_20261202_1530", "CM-71 class arithmetic; global BSD open"),
]
STANDARDS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_PATTERN = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
ERROR_PATTERN = re.compile(r"(?m)^\S*.*error:\s")


def manifest_map(p):
    for name in ("SHA256.sources", "SOURCE_SHA256SUMS", "SHA256SUMS"):
        file = p / name
        if file.is_file():
            d = {}
            for line in file.read_text(errors="replace").splitlines():
                m = re.fullmatch(r"([0-9a-f]{64})\s+[*]?(.+)", line.strip())
                if m:
                    d[(p / m[2]).resolve()] = m[1]
            return name, d
    raise FileNotFoundError(f"No source SHA manifest for {p}")


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def write_csv(p, fields, rows):
    with open(p, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--root", type=Path, default=Path("/root/work/shared/weakbsd-solve-gpt"))
    a.add_argument("--out", type=Path, default=Path("."))
    args = a.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    release_rows, endpoint_rows, violations = [], [], []
    for rid, folder, status in RELEASES:
        p = args.root / folder
        assert p.is_dir(), p
        mf_name, mf = manifest_map(p)
        for f, target in mf.items():
            if not f.is_file() or sha(f) != target:
                violations.append(f"source-pin mismatch: {folder}: {f}")
        logs = sorted(p.glob("*.replay.log"))
        if not logs:
            violations.append(f"no historic replay logs: {folder}")
        axiom_count, saw_errors, saw_sorry, incomplete = 0, 0, 0, 0
        for log in logs:
            module = log.name[:-len(".replay.log")]
            src = (p / (module + ".lean")).resolve()
            if src not in mf:
                violations.append(f"unlisted production module: {folder}/{module}")
            if not src.is_file():
                violations.append(f"missing production source: {folder}/{module}")
            text = log.read_text(errors="replace")
            if ERROR_PATTERN.search(text):
                saw_errors += 1
            if "sorryAx" in text:
                saw_sorry += 1
            matches = AXIOM_PATTERN.findall(text)
            if text.count("depends on axioms:") != len(matches):
                incomplete += 1
                violations.append(f"unparsed axiom print: {folder}/{module}")
            for theorem, as_text in matches:
                axioms = [q.strip() for q in as_text.split(",") if q.strip()]
                nonstandard = [q for q in axioms if q not in STANDARDS]
                if nonstandard:
                    violations.append(f"non-standard axiom: {folder}/{module}/{theorem}: {nonstandard}")
                axiom_count += 1
                endpoint_rows.append(dict(
                    release_id=rid, release_directory=folder, module=module, theorem=theorem,
                    recorded_axioms=";".join(axioms), has_nonstandard_axiom=int(bool(nonstandard)),
                    source_sha256=sha(src) if src.is_file() else "MISSING",
                    github_archive_source_path=("oracle/evidence/lts-arena-20261128/weakbsd/box-src/root/work/shared/weakbsd-solve-gpt/" + folder + "/" + module + ".lean"),
                    source_path=str(src), original_replay_log=str(log),
                    evidence_level="original-source-pin-plus-historic-axiom-log-NOT-new-Lean-replay",
                ))
        replay = p / "REPLAY.full.log"
        text = replay.read_text(errors="replace") if replay.is_file() else ""
        if ERROR_PATTERN.search(text):
            violations.append(f"error in full replay: {folder}")
        if saw_errors or saw_sorry:
            violations.append(f"error or sorryAx in replay logs: {folder}")
        release_rows.append(dict(
            release_id=rid, directory=folder,
            existing_original_lean_sources=len(list(p.glob("*.lean"))),
            logged_production_modules=len(logs),
            named_axiom_prints=axiom_count,
            source_manifest_file=mf_name, source_pin_rows=len(mf),
            source_pin_failures=sum(1 for f, target in mf.items() if not f.is_file() or sha(f) != target),
            replay_log_errors=saw_errors, replay_log_sorryAx=saw_sorry, unparsed_axiom_entries=incomplete,
            final_logged_sentinel=(text.strip().splitlines()[-1] if text.strip() else "ABSENT"),
            status_boundary=status,
            evidence_level="source-hash-and-existing-replay-receipt-audit-not-recompile",
        ))

    write_csv(args.out / "PASS4_RELEASE_LEDGER.csv", list(release_rows[0].keys()), release_rows)
    write_csv(args.out / "PASS4_ENDPOINT_LEDGER.csv", list(endpoint_rows[0].keys()), endpoint_rows)
    summary = {
        "audit_kind": "original bytes and existing replay/axiom log crosscheck (NOT fresh Lean recompile)",
        "releases": len(release_rows),
        "production_modules": sum(int(r["logged_production_modules"]) for r in release_rows),
        "named_endlpoint_axiom_entries": len(endpoint_rows),
        "manifest_sha256_failures": sum(int(r["source_pin_failures"]) for r in release_rows),
        "violations": violations,
        "release_summary": release_rows,
    }
    (args.out / "PASS4_RECEIPT_AUDIT.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k:v for k,v in summary.items() if k != "release_summary"},indent=2))
    if violations:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
