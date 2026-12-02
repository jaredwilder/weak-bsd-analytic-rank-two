#!/usr/bin/env python3
"""Independent end-to-end Lean replay of the current weakBSD campaign.
Records exact compiler outputs. Does NOT turn a failed theorem into a proof.
Only process that invokes Lean, not fabricated result objects.
"""
from pathlib import Path
import subprocess, json, re, datetime, hashlib, os
root = Path("/root/work/shared/weakbsd-solve-gpt")
out = root / "GPT6_CAMPAIGN_20261130"
out.mkdir(parents=True, exist_ok=True)
project = Path("/root/arena/slots/fable-bsd/.oma/formal-conjectures")
common = ":".join([str(root/"fearless-replay-build"), str(root)])
standard = [
  ("P01", "GPT6CampaignAnalyticUnique.lean", True),
  ("P02", "GPT6CampaignRealAxis.lean", True),
  ("P03", "GPT6CampaignPositiveTail.lean", True),
  ("P04", "GPT6CampaignLocalRegularity.lean", True),
  ("P05", "GPT6Step02FullAnalyticBridge.lean", True),
  ("P06", "GPT6Step02Parity.lean", True),
  ("P07", "GPT6Step02Unbounded.lean", True),
  ("P08", "GPT62PrimeToContinuationNoHM.lean", True),
  ("P09", "GPTConsolidatedFinalCore.lean", True),
  ("P10", "FearlessFinal.lean", True),
  ("P11", "GPT6Step02R2H1Obstruction.lean", True),
  ("P12", "GPT6_CAMPAIGN_Whole_Modular.lean", False),
  ("P13", "GPT6_CAMPAIGN_Whole_Dyadic.lean", False),
  ("P14", "GPTDoctrineRounds/Batch02.lean", False),
  ("P15", "GPTDoctrineRounds/Batch09.lean", False),
  ("P16", "GPTDoctrineRounds/Batch16.lean", False),
  ("P17", "GPTDoctrineRounds/Batch23.lean", False),
]
report = []
for k, rel, expect_clean in standard:
    source = root / rel
    log = out / f"{k}.log"
    cmd = f'LEAN_PATH="{common}:$LEAN_PATH" lean "{source}"'
    try:
        p = subprocess.run(["lake","env","bash","-c",cmd],cwd=project,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=360)
        txt = p.stdout
        rc = p.returncode
    except subprocess.TimeoutExpired as e:
        txt = "TIMEOUT 360s: " + str(e)
        rc = 124
    log.write_text(txt)
    error_lines = [l for l in txt.splitlines() if ": error:" in l]
    axioms = [l for l in txt.splitlines() if "depends on axioms:" in l]
    rows = {
        "id": k, "source":rel, "sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
        "exit_code":rc, "expected_clean":expect_clean,
        "error_lines":error_lines[:15],
        "axiom_lines":axioms[:15],
        "sorryAx_seen": "sorryAx" in txt,
        "log_path":str(log),
    }
    report.append(rows)
    print(f'{k} rc={rc} errors={len(error_lines)} expected={int(expect_clean)} sorryAx={int("sorryAx" in txt)} {rel}',flush=True)
(out/"results.json").write_text(json.dumps(report,indent=2,ensure_ascii=False))
summary = {
  "date_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
  "compiler":"Lean 4.33.1",
  "target": "type_of% @WeierstrassCurve.Affine.Rat.weakBSD",
  "checks":len(report),
  "clean":sum(r["exit_code"] == 0 for r in report),
  "failed":sum(r["exit_code"] != 0 for r in report),
  "unexpected": [r["source"] for r in report if (r["exit_code"] == 0)!=r["expected_clean"]],
  "whole_target_kernel_clean":False,
  "note":"28 prior full-target shots inside 4 compiler batches plus 3 fresh whole-target shots; these are not 29 conversational doctrine gates.",
}
(out/"summary.json").write_text(json.dumps(summary,indent=2))
print("SUMMARY",json.dumps(summary),flush=True)
