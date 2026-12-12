"""prior_art.py - find Lean proofs that already exist (Mathlib PRs, open or closed) before hand-proving.

Born 12-11 /solve fullBSD_Q (kbk process): ~10 combo steps were spent hand-building the elliptic-sequence
law for normEDS, while Mathlib PR #13782 (closed) already proved it and PR #41197 (open) carries the whole
multiplication formula on a recent Mathlib. Porting #13782's file closed the law in one 9-minute builder
run. This tool makes that search the first move whenever the kernel stalls on a named mathematical object.

Usage:
  python prior_art.py "<words>" ["<more words>" ...]   # searches mathlib4 PRs (all states), newest first
  python prior_art.py --selftest                        # the known hits must come back
"""
from __future__ import annotations

import json
import subprocess
import sys

REPO = "leanprover-community/mathlib4"


def search(words: str, limit: int = 12) -> list[dict]:
    r = subprocess.run(
        ["gh", "search", "prs", "--repo", REPO, words, "--limit", str(limit),
         "--json", "number,title,state,updatedAt"],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise RuntimeError(r.stderr.strip() or "gh search failed")
    rows = json.loads(r.stdout or "[]")
    return sorted(rows, key=lambda x: x.get("updatedAt", ""), reverse=True)


def show(words: str) -> None:
    print(f"== {words}")
    for row in search(words):
        print(f"  #{row['number']:<6} {row['state']:<7} {row['updatedAt'][:10]}  {row['title']}")


def selftest() -> int:
    checks = [
        ("ZSMul formula", 13782, "the closed 2024 multiplication-formula PR"),
        ("ZSMul formula", 41197, "the open bump of #13782"),
        ("elliptic divisibility", 42453, "merged: normalised EDS is an elliptic sequence"),
    ]
    ok = 0
    for words, num, what in checks:
        nums = {row["number"] for row in search(words, 20)}
        good = num in nums
        print(("PASS " if good else "FAIL ") + f"#{num} found for '{words}' ({what})")
        ok += good
    print(f"SELFTEST {ok}/{len(checks)}")
    return 0 if ok == len(checks) else 1


def main(argv: list[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[0] == "--selftest":
        return selftest()
    for words in argv:
        show(words)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
