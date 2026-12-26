"""lc_walls.py - what the /solve judge will demand of the NEXT reply, read from its own state file (read-only).

  python -u LC/lc_walls.py [session-id-prefix]        default 615217b5
Prints: the step and its door, how many numbered ideas that door needs, how many kernel runs, and every kernel goal
on record with its age - a goal whose age has reached the limit must NOT be printed unchanged again (the judge
refuses 'A KERNEL GOAL HAS STOOD').  Born kbk process 12-24: six refusals in steps 1-5 came from these rules
(idea counts 3 / 5 / 8 by door, a goal standing 2 steps, the wall read from the last kernel output), each one costing
a refire of every idea file (4-10 min).
  python -u LC/lc_walls.py --selftest
"""
import glob, json, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
STATE = os.path.join(ROOT, "oracle", "runtime", "state", "combo")
MIN_BY_DOOR = {"jspace": 8, "impossible": 5, "thinkbigger": 3}
STAND_MAX = 2


def report(st):
    k = st.get("k", 0)
    steps = st.get("steps") or []
    cur = steps[k - 1] if 0 < k <= len(steps) else {}
    door = cur.get("name", "?")
    m = re.search(r"--rounds\s+(\d+)", cur.get("args") or "")
    lines = ["STEP %d/%d  door=/%s" % (k, len(steps), door),
             "IDEAS needed (numbered, each with its own fired file): %d" % MIN_BY_DOOR.get(door, 0),
             "KERNEL RUNS needed this step: %d" % max(1, int(m.group(1)) if (m and door == "kbk") else 1)]
    age = st.get("wall_age") or {}
    for g, a in sorted(age.items(), key=lambda kv: -kv[1]):
        flag = "  <== MUST CHANGE THIS STEP" if a >= STAND_MAX else ""
        lines.append("  age %d  %s%s" % (a, g[:150], flag))
    if not age:
        lines.append("  (no kernel goal on record)")
    return lines


def selftest():
    st = {"k": 2, "steps": [{"name": "sota", "args": ""}, {"name": "jspace", "args": ""}],
          "wall_age": {"goal: a": 2, "goal: b": 1}}
    out = "\n".join(report(st))
    st2 = {"k": 1, "steps": [{"name": "kbk", "args": "process --rounds 3 x"}], "wall_age": {}}
    out2 = "\n".join(report(st2))
    ok = ["IDEAS needed (numbered, each with its own fired file): 8" in out, "MUST CHANGE THIS STEP" in out,
          out.count("MUST CHANGE") == 1, "KERNEL RUNS needed this step: 3" in out2, "no kernel goal" in out2,
          "KERNEL RUNS needed this step: 1" in out]
    print("SELFTEST %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    sid = sys.argv[1] if len(sys.argv) > 1 else "615217b5"
    hits = glob.glob(os.path.join(STATE, sid + "*.json"))
    if not hits:
        sys.exit("NO STATE for session %s in %s" % (sid, STATE))
    print("\n".join(report(json.load(open(hits[0], encoding="utf-8")))))
