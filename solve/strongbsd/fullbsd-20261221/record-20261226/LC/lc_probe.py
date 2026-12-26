"""lc_probe.py - fast kernel loop for the rank-0 lattice lemma (kbk process r1, 615217b5, 12-24).

Why: every attempt at the lattice goal was fired as the whole 5,600-line proof: 146 s kernel on the idle box, about
330 s wall under contention (LC/time_cold.log, fire timestamps).  The lattice goal's context needs only the shot's
imports and the real-period definitions, so a lemma for it is developed here in a small file and installed in the
whole proof once it is clean.

  python -u LC/lc_probe.py BODY.lean [--base LC4_fullBSD_Q.lean]
Builds logs-side file LCProbe_<body stem>.lean = the base's own import header + the base's real-period definitions
(copied verbatim, lines `namespace WeierstrassCurve` / `section Real` .. `end Real`) + BODY, fires it with
graph/probe.sh, prints wall seconds, the error count and every error line.
  python LC/lc_probe.py --selftest      (offline: header + definition extraction on the base)
"""
import io, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def header(base_text):
    lines = base_text.splitlines()
    imp = []
    for l in lines:
        if l.startswith("module") or l.startswith("public import ") or l.startswith("import "):
            imp.append(l)
        elif l.startswith("/-!") or l.startswith("noncomputable section"):
            break
    i = next(k for k, l in enumerate(lines) if l.strip() == "section Real")
    j = next(k for k, l in enumerate(lines) if l.strip() == "end Real" and k > i)
    defs = lines[i:j + 1]
    return imp, defs


def build(base, body_path):
    t = io.open(os.path.join(ROOT, base), encoding="utf-8").read()
    imp, defs = header(t)
    body = io.open(body_path, encoding="utf-8").read()
    out = "\n".join(imp) + "\n\nnoncomputable section\n\nnamespace WeierstrassCurve\n\n" + "\n".join(defs) + \
        "\n\nend WeierstrassCurve\n\n" + body + "\n"
    stem = "LCProbe_" + os.path.splitext(os.path.basename(body_path))[0]
    dst = os.path.join(ROOT, "LC", stem + ".lean")
    io.open(dst, "w", encoding="utf-8", newline="\n").write(out)
    return dst, stem


def selftest():
    base = "LC4_fullBSD_Q.lean"
    imp, defs = header(io.open(os.path.join(ROOT, base), encoding="utf-8").read())
    ok = [imp[0].strip() == "module", any("import all" in l for l in imp), len(imp) >= 20,
          any("def realPeriodIntegrand" in l for l in defs), any("def realPeriod " in l for l in defs),
          defs[0].strip() == "section Real" and defs[-1].strip() == "end Real"]
    print("SELFTEST %d/%d  imports=%d def_lines=%d" % (sum(ok), len(ok), len(imp), len(defs)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    a = sys.argv[1:]
    if "--selftest" in a:
        sys.exit(selftest())
    base = a[a.index("--base") + 1] if "--base" in a else "LC4_fullBSD_Q.lean"
    if "--build" in a:   # build only; LC/lc_probe.sh fires it (the Python-side fire below is not trusted, see .sh)
        dst, stem = build(base, a[a.index("--build") + 1])
        print(os.path.relpath(dst, ROOT).replace("\\", "/"))
        sys.exit(0)
    sys.exit("use: bash LC/lc_probe.sh BODY.lean   (direct Python fire removed 12-24: it reported a false clean)")
    dst, stem = build(base, a[0])
    t = time.time()
    r = subprocess.run(["bash", "graph/probe.sh", os.path.relpath(dst, ROOT).replace("\\", "/")], cwd=ROOT,
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    sec = time.time() - t
    out = r.stdout + r.stderr
    errs = [l for l in out.splitlines() if "error" in l]
    print("PROBE %s  wall=%.0f s  errors=%d" % (stem, sec, len(errs)), flush=True)
    for l in out.splitlines():
        if "error" in l or "EXIT" in l or "axioms" in l or l.startswith("  ") or "⊢" in l:
            print(l[:400], flush=True)
