#!/usr/bin/env python3
"""Read-only, bounded Lean replay with explicit missing .olean path recovery.
Never overwrites imported .olean files. Writes local receipts and a path manifest.
A clean exit is a local replay, not an exhaustive independent dependency rebuild.
"""
import argparse, hashlib, json, os, re, subprocess, time
from pathlib import Path

ROOT = Path("/root/arena/slots/fable-bsd/.oma/formal-conjectures")
B = Path("/root/claude-solve/bridgefam")
OUT = Path("/root/work/estate-novelty-resume")
SEARCH_ROOTS = [Path("/root/claude-solve"), Path("/root/arena/solve"),
                Path("/root/work/shared/weakbsd-solve-gpt")]
SEEDS = [
    str(Path("/root/work/shared/weakbsd-solve-gpt")),
    str(Path("/root/claude-solve/rankfam")),
    str(Path("/root/arena/solve/e13kern/olean")),
    str(Path("/root/arena/solve/headn/olean")),
    str(Path("/root/arena/solve/close2937/olean")),
    str(Path("/root/arena/solve/b41/olean")),
    str(Path("/root/claude-solve/link41/olean")),
    str(B / "olean"),
]
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, choices=[137,257,313,353,457])
    ap.add_argument("--max-seconds", type=int, default=55)
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    source = B / ("E%dFinal.lean" % args.n)
    state = OUT / ("fresh_E%d_paths.json" % args.n)
    log = OUT / ("fresh_E%d_final.log" % args.n)
    dirs = json.loads(state.read_text()) if state.exists() else SEEDS[:]
    seen = set(dirs)
    mapping = {}
    for root in SEARCH_ROOTS:
        for folder, _, names in os.walk(root):
            for name in names:
                if name.endswith(".olean"):
                    mapping.setdefault(name, []).append(str(Path(folder)))
    deadline = time.monotonic() + args.max_seconds
    checks = []
    for attempt in range(1, 21):
        left = deadline - time.monotonic()
        if left < 6:
            print("STOP wall budget; path state saved")
            break
        env = os.environ.copy()
        env["LEAN_PATH"] = env.get("LEAN_PATH","") + ":" + ":".join(dirs)
        start = time.monotonic()
        try:
            cp = subprocess.run(["lake", "env", "lean", "--root=" + str(B/"olean"), str(source)],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=max(2,int(left)-2))
            output = cp.stdout.decode("utf-8","replace")
            rc = cp.returncode
        except subprocess.TimeoutExpired as e:
            output = (e.stdout or b"").decode("utf-8","replace")
            rc = 124
        log.write_text(output)
        print("attempt",attempt,"rc",rc,"seconds",round(time.monotonic()-start,1),
              "log_sha256",digest(log))
        checks.append({"attempt":attempt,"rc":rc,"log_sha256":digest(log)})
        if rc == 0:
            print("REPLAY_SUCCESS",source,"source_sha256",digest(source))
            print("AXIOMS", [x for x in output.splitlines() if "depends on axioms:" in x][-3:])
            break
        m=re.search(r"unknown module prefix '([^']+)'",output)
        if not m:
            print("BLOCKER",output[:400].replace("\n"," | "))
            break
        mod=m.group(1).replace(".","/")
        candidates=sorted(set(mapping.get(mod.split("/")[-1]+".olean",[])))
        if len(candidates) != 1:
            print("AMBIGUOUS_OR_MISSING",m.group(1),candidates[:20])
            break
        d=candidates[0]
        if d in seen:
            print("STILL_MISSING_DESPITE_PATH",m.group(1),d)
            break
        dirs.append(d);seen.add(d);state.write_text(json.dumps(dirs,indent=2)+"\n")
        print("ADD_DEPENDENCY_DIRECTORY",m.group(1),d)
    record={"source":str(source),"source_sha256":digest(source),"log":str(log),
            "log_sha256":digest(log) if log.exists() else None,"checks":checks,"lean_path":dirs,
            "project_commit":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib_commit":"0df444a360eaa60ab8c11dca51a86af692955474",
            "lean_toolchain":"v4.33.1",
            "boundary":"Read-only replay of one final source using existing .olean imports; not clean transitive compilation."}
    (OUT/("fresh_E%d_replay_manifest.json"%args.n)).write_text(json.dumps(record,indent=2)+"\n")
    print("SOURCE_SHA",record["source_sha256"])
    print("RESULT",checks[-1] if checks else "NO_ATTEMPT")

if __name__=="__main__":
    main()
