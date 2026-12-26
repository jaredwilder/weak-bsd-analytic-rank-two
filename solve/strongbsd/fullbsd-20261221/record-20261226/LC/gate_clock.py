"""gate_clock.py - time every local pre-fire gate of graph/om_fire.sh on one shot (kbk process, 615217b5, 12-24).
usage (from solve-strongbsd-20261221): python -u LC/gate_clock.py SHOT.lean
Prints one line per gate: seconds, exit code, gate name.  The kernel time on the box is measured separately
(LC/time_cold.log)."""
import os, subprocess, sys, time
f = sys.argv[1]
env = dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1")
gates = [
    ("fire_gate", ["python", "graph/fire_gate.py", f]),
    ("paren_gate", ["python", "graph/paren_gate.py", f]),
    ("hole_lint", ["python", "graph/hole_lint.py", f]),
    ("swallow_lint", ["python", "graph/swallow_lint.py", f]),
    ("name_truth", ["python", "../../frontier_formalizer/offense_names.py", "names", "--map", "graph/oai_decls.tsv.gz",
                    "--shot", f]),
]
tot = 0.0
for name, cmd in gates:
    t = time.time()
    r = subprocess.run(cmd, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    d = time.time() - t
    tot += d
    print("%7.1f s  rc=%d  %s" % (d, r.returncode, name), flush=True)
print("%7.1f s  TOTAL local gates" % tot, flush=True)
