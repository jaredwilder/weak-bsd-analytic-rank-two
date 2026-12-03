"""Count the distinct kernel-checked theorems in the whole weak BSD record (2026-12-02).

A theorem counts when a Lean compile log prints `'<name>' depends on axioms: [...]` with ONLY the three standard axioms
(propext, Classical.choice, Quot.sound), and that log has no sorryAx and no `error:`.
Sources: GPT Stage 1's HISTORICAL_AXIOM_PRINTS register (box logs, 14,633 rows) + the estate's local compile logs.
A theorem may carry hypotheses; this counts kernel-checked statements, not unconditional curve closes.

usage: python count_clean_theorems.py   (run from anywhere; paths are relative to this file)
"""
import collections
import csv
import gzip
import io
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
WB = os.path.dirname(HERE)
REG = os.path.join(WB, "gpt-stage1", "2026-12-02", "index", "HISTORICAL_AXIOM_PRINTS.tsv.gz")
STD = {"propext", "Classical.choice", "Quot.sound"}
PAT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def lane(path):
    if path.startswith("/root/claude-solve") or "/slots/claude" in path or "/slots/opus" in path:
        return "claude"
    if "/slots/gpt" in path or path.startswith("/root/work"):
        return "gpt"
    return "other"


def main():
    rows = list(csv.DictReader(io.TextIOWrapper(gzip.open(REG), encoding="utf-8", errors="replace"), delimiter="\t"))
    box = [r for r in rows if r["standard_axioms_only"] == "True" and r["log_has_sorryAx"] == "False" and r["log_has_error"] == "False"]
    box_names = {r["theorem"] for r in box}
    by_lane = collections.defaultdict(set)
    for r in box:
        by_lane[lane(r["log_path"])].add(r["theorem"])
    local, logs = set(), 0
    for sub in ("race", "solve", "repo", os.path.join("..", "..", "bsd-positive-rank-20261130")):
        for dp, _, fs in os.walk(os.path.join(WB, sub)):
            if "box-rescue" in dp:
                continue
            for f in fs:
                if not f.endswith((".out", ".log", ".box", ".err", ".txt")):
                    continue
                t = open(os.path.join(dp, f), encoding="utf-8", errors="replace").read()
                if "sorryAx" in t or re.search(r"\berror\b:", t):
                    continue
                hit = False
                for m in PAT.finditer(t):
                    if {a.strip() for a in m.group(2).split(",") if a.strip()} <= STD:
                        local.add(m.group(1))
                        hit = True
                logs += hit
    allnames = box_names | local
    print(f"box register rows: {len(rows)}; std-axiom rows in clean logs: {len(box)}")
    print(f"distinct std-axiom theorems, box logs: {len(box_names)} "
          f"(gpt lane {len(by_lane['gpt'])}, claude lane {len(by_lane['claude'])}, other {len(by_lane['other'])})")
    print(f"distinct std-axiom theorems, estate local logs: {len(local)} from {logs} clean logs")
    print(f"UNION distinct kernel-checked theorems (std axioms, no sorry, no error): {len(allnames)}")
    wb = sorted(n for n in allnames if re.search(r"(?i)weakBSD", n))
    print(f"of which name a weakBSD statement: {len(wb)}")


if __name__ == "__main__":
    main()
