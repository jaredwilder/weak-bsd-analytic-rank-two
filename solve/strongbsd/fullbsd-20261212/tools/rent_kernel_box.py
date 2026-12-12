"""Rent ONE plain Lean kernel box for the fullBSD_Q /solve run: estate picker + rent + ssh wait, NO tunnel/server
(the 12-10 failover destroyed a working box because its cloudflared step failed; the kernel needs only ssh)."""
import os
import sys

os.environ.setdefault("GPT_BOX_NAME", "solvebsd")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "tools", "burst"))
import gpt_box  # noqa: E402

st = gpt_box.rent()
gpt_box.wait_ssh(st)
gpt_box.save(st)
print("KERNEL_BOX_READY instance=%s host=%s port=%s usd_h=%.4f" % (st["instance"], st.get("host"), st.get("port"),
                                                                     st["usd_h"]), flush=True)
