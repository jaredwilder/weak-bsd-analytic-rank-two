"""waitbox.py LOGNAME [max_s]: poll the box until /root/claude-solve/bridgefam/LOGNAME.log has LEAN_RESULT, then print
the errors (trimmed), the axioms lines and the result line."""
import subprocess, sys, time
B = "C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh"
name = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 570
t0 = time.time()
def run(cmd):
    try:
        return subprocess.run(["bash", B, "run", cmd], capture_output=True, text=True, timeout=120,
                              encoding='utf-8', errors='replace').stdout
    except Exception as e:
        return f"ERR {e}"
while time.time() - t0 < mx:
    s = run(f"grep -h LEAN_RESULT /root/claude-solve/bridgefam/{name}.log")
    if 'LEAN_RESULT' in s:
        break
    time.sleep(25)
print(run(f"cd /root/claude-solve/bridgefam; grep -B2 -A14 ' error' {name}.log | grep -v '^ *cF[0-9]* [0-9]* = \\|^ *m = ' | head -90; "
          f"grep -h 'depends on axioms\\|LEAN_RESULT' {name}.log; date +%T"), flush=True)
