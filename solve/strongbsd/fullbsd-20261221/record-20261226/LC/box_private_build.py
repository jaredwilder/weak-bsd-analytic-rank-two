"""box_private_build.py - run ON THE BOX from /root/lc_build:
    python3 -u box_private_build.py TARGET_MODULE [PROBE.lean]          (env: LC_MAX_MISSING, LC_JOBS)
Compile the NOT-yet-compiled part of one OAI module's import cone into a PRIVATE directory (/root/lc_build), then
optionally check a probe file against it. The shared build tree /root/oai/lean/.lake/build is only READ: nothing there
is written, and lake is used only as `lake env` (it sets the search path, it builds nothing).
Born step 19 (615217b5): Twists.Symbols (the library's symbol_span) had 3 uncompiled modules in a 228-module cone.
v2 (step 20): LC_JOBS compiles in parallel - a module starts as soon as every missing import of it is done - so the
420-module cone of Proofs.JointPeriods is minutes, not hours. One failure stops new starts and is printed with its
first error lines. Progress goes to stdout line by line (run with -u, redirect to a log).
Refuses a cone with more than LC_MAX_MISSING modules to compile (default 12): a big build is a decision."""
import concurrent.futures as cf, os, re, subprocess, sys, time

ROOT = "/root/oai/lean"
BUILD = ROOT + "/.lake/build/lib/lean"
PRIV = "/root/lc_build"
MAX = int(os.environ.get("LC_MAX_MISSING", "12"))
JOBS = int(os.environ.get("LC_JOBS", "1"))
target = sys.argv[1]
probe = sys.argv[2] if len(sys.argv) > 2 else None
IMP = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)")


def rel(mod):
    return mod.replace(".", "/")


def built(mod):
    return os.path.exists(os.path.join(BUILD, rel(mod) + ".olean")) or \
        os.path.isfile(os.path.join(PRIV, rel(mod) + ".olean"))


def imports(mod):
    p = os.path.join(ROOT, rel(mod) + ".lean")
    out = []
    if os.path.exists(p):
        with open(p, encoding="utf-8", errors="replace") as fh:
            for ln in fh:
                m = IMP.match(ln)
                if m and m.group(1).startswith("OAI."):
                    out.append(m.group(1))
    return out


deps, seen, order = {}, set(), []


def visit(mod):
    if mod in seen:
        return
    seen.add(mod)
    ds = imports(mod)
    for d in ds:
        visit(d)
    if not built(mod):
        order.append(mod)
        deps[mod] = ds


sys.setrecursionlimit(100000)
visit(target)
todo = set(order)
for m in order:
    deps[m] = [d for d in deps[m] if d in todo]
print("TARGET %s  cone=%d  to compile=%d  jobs=%d" % (target, len(seen), len(order), JOBS), flush=True)
if len(order) > MAX:
    sys.exit("REFUSED: %d modules to compile (max %d; set LC_MAX_MISSING to allow)" % (len(order), MAX))
# Lean resolves a whole package from the FIRST search root that has its top folder, so a private root holding only
# the new modules shadows every compiled OAI module. Mirror the shared tree here as SYMLINKS (-s), never clobbering
# (-n): the shared tree is only read, new modules land beside the links as real files.
t0 = time.time()
subprocess.run(["cp", "-rsn", BUILD + "/OAI", PRIV + "/"], check=False)
print("MIRROR of shared OAI build (symlinks) %.0fs" % (time.time() - t0), flush=True)
env = dict(os.environ, PATH="/root/.elan/bin:" + os.environ.get("PATH", ""))
lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, env=env, capture_output=True, text=True).stdout.strip()
LP = PRIV + ":" + lp
env["LEAN_PATH"] = LP


def compile_one(mod):
    out = os.path.join(PRIV, rel(mod) + ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t = time.time()
    r = subprocess.run(["lean", "-o", out, "-i", out[:-6] + ".ilean", rel(mod) + ".lean"],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    msg = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l]
    return mod, r.returncode, time.time() - t, " | ".join(msg[:3])[:700]


T0 = time.time()
done, failed, running = set(), [], {}
with cf.ThreadPoolExecutor(max_workers=JOBS) as ex:
    pending = list(order)
    while (pending or running) and not failed:
        for m in [m for m in pending if all(d in done for d in deps[m])]:
            if len(running) >= JOBS:
                break
            pending.remove(m)
            running[ex.submit(compile_one, m)] = m
        if not running:
            failed.append(("DEADLOCK", 1, 0, "no module is ready: %s" % pending[:5]))
            break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for f in fin:
            running.pop(f)
            mod, rc, secs, msg = f.result()
            if rc == 0:
                done.add(mod)
                print("COMPILED %d/%d %s %.0fs" % (len(done), len(order), mod, secs), flush=True)
            else:
                failed.append((mod, rc, secs, msg))
                print("FAILED %s rc=%d %.0fs %s" % (mod, rc, secs, msg), flush=True)
print("BUILD %s compiled=%d of %d failed=%d wall=%.0fs" % ("DONE" if not failed else "STOPPED", len(done), len(order),
                                                            len(failed), time.time() - T0), flush=True)
if failed:
    sys.exit(1)
if probe:
    t = time.time()
    r = subprocess.run(["lean", probe], cwd=ROOT, env=env, capture_output=True, text=True)
    print("PROBE %s rc=%d %.0fs" % (probe, r.returncode, time.time() - t), flush=True)
    for l in (r.stdout + r.stderr).splitlines():
        if "has local changes" not in l:
            print(l[:400], flush=True)
