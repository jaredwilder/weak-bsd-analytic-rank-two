"""box_live.py - read-only: list this account's live Vast instances (id, label, price per hour, state) through the
estate's own tool oracle/tools/burst/vast.py. Rents nothing, stops nothing.   usage: python -u LC/box_live.py"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "oracle", "tools", "burst"))
import vast  # noqa: E402

for i in vast.instances():
    print("id=%s label=%s $/h=%s state=%s cpu=%s ssh=%s:%s" % (
        i.get("id"), i.get("label"), i.get("dph_total"), i.get("actual_status"), i.get("cpu_cores_effective"),
        i.get("ssh_host"), i.get("ssh_port")))
