"""box_destroy.py - destroy the shared strong-BSD campaign box (Vast 67380529) and PROVE it is gone, through the
estate's own owner oracle/tools/burst/vast.py destroy_and_prove (records the destroy with its reason in
oracle/evidence/burst/destroy_log.jsonl, then lists the account's instances until the box is absent).

Operator's order, 2026-12-26 (verbatim): "next safe point time to bring the results back and ledger/shut down
expensive box. messaging all bsd sessions this."

Refuses unless --yes is passed, and refuses any instance id other than the campaign box.
usage: python -u LC/box_destroy.py --yes
"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "oracle", "tools", "burst"))
import vast  # noqa: E402

BOX = 67380529
LABEL = "strongbsd-campaign-2"


def main() -> int:
    if "--yes" not in sys.argv:
        raise SystemExit("REFUSED: pass --yes (this destroys the rented box and its disk)")
    mine = [i for i in vast.instances() if i.get("id") == BOX]
    if not mine:
        print("box %d is not listed: already gone" % BOX)
        return 0
    if str(mine[0].get("label")) != LABEL:
        raise SystemExit("REFUSED: instance %d carries label %r, expected %r" % (BOX, mine[0].get("label"), LABEL))
    print("destroying %d (%s, $%.3f/h)" % (BOX, LABEL, float(mine[0].get("dph_total") or 0)))
    ok = vast.destroy_and_prove(BOX, print, reason="operator 2026-12-26: results home, ledgered; shut down the "
                                "expensive box (session 615217b5, box quiet 3 checks in a row)")
    print("GONE" if ok else "STILL LISTED - CHECK THE VAST CONSOLE")
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
