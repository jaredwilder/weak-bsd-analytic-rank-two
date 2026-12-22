"""fire_gate.py - the Obligation Master's PRE-FIRE GATE.  Run it on a shot BEFORE it goes to the box:

    python graph/fire_gate.py K13_fullBSD_Q.lean        # exit 0 = FIRE, exit 1 = REFUSED (reasons printed)

REFUSE (each cost real fires on 12-21):
  * DUPLICATE  - the same declaration name declared twice in the file (K2, K6, K8, K12: 4 fires)
  * USE-BEFORE-DECL - a name declared in this file is used above its declaration (I8b, K12: 798 used, 819 declared)
WARN (printed, does not refuse):
  * PIN-ABSENT - a dotted Mathlib name absent from the pinned Mathlib d13f23b7 index (OAI./TauCeti./own names skipped;
                 to_additive names can read absent - check the multiplicative source)
  * READY-FILE - a ?hole in the shot has a ready graph/ closer (route_table.py) whose key lemma the shot never uses
Selftest: python graph/fire_gate.py --selftest
"""
import os, re, subprocess, sys

G = os.path.dirname(os.path.abspath(__file__))
D = os.path.dirname(G)
DECL = re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|instance)\s+([A-Za-z_][\w'.₀-₉]*)", re.M)
KEY = {  # route_table ready file -> lemma name a shot must use to have taken the ready route
    "gemini_q4a_fire_v2.lean": ("Q4a_add_", ["line_passes_through_neg_add", "nonsingular_of_line_on_cubic"]),
    "R2_twist_decoupling.lean": ("M8b2", ["M8b2_of_twisted_identity", "deriv2_mul_of_double_zero"]),
    "R1_pairing_index_sq.lean": ("M8b1", ["pairing_eq_index_sq_mul_reg"]),
}


def strip_comments(t):
    t = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), t, flags=re.S)
    return re.sub(r"--[^\n]*", "", t)


def check(text):
    refuse, warn = [], []
    body = strip_comments(text)
    lines = body.split("\n")
    # namespace stack per line, so FullBSDTower.x and FullBSDQ.x are different names (K13 false positive)
    ns_at, stack = [], []
    for l in lines:
        m = re.match(r"^\s*namespace\s+(\S+)", l)
        e = re.match(r"^\s*end\s+(\S+)", l)
        if m:
            stack.append(m.group(1))
        elif e and stack and stack[-1] == e.group(1):
            stack.pop()
        ns_at.append(".".join(stack))
    decls = []
    for m in DECL.finditer(body):
        ln = body[:m.start()].count("\n") + 1
        decls.append((m.group(1).split(".")[-1], ln, ns_at[ln - 1]))
    seen, full = {}, {}
    for name, ln, ns in decls:
        key = ns + "." + name
        if key in full:
            refuse.append(f"DUPLICATE {key}: declared at {full[key]} and again at {ln} - keep ONE copy")
        else:
            full[key] = ln
            seen.setdefault(name, ln)
    for name, dln in seen.items():
        rx = re.compile(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])")
        for i, l in enumerate(lines[:dln - 1], 1):
            if rx.search(l) and not DECL.match(l):
                refuse.append(f"USE-BEFORE-DECL {name}: used at line {i}, declared at {dln} - move the declaration up")
                break
    # ring inside `first`: ring falls back to ring_nf and does not FAIL, so later alternatives never run
    # (found by the parent 12-21 in the Gemini Q4a elim chain); use ring1
    for i, l in enumerate(lines):
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        if re.search(r"first\s*\|\s*ring\s*\|", l) or (re.match(r"^\s*\|\s*ring\s*$", l) and re.match(r"^\s*\|", nxt)):
            warn.append(f"RING-IN-FIRST line {i + 1}: `ring` never fails (falls back to ring_nf), so later `first` alternatives never run - use ring1")
    # 12-22 /kbk process: a named ?Hole reached through `exact` or `obtain ... :=` inside a nested `(by ...)` cost two
    # shot generations - OM2/OM3 lost the enclosing `have hreal` ("Unknown identifier `hreal`"), OM6A/B got "don't know
    # how to synthesize placeholder". `refine` (OM6C) or term-mode Exists.elim + congrArg (OM5) keep the hole a goal.
    nested = re.compile(r"\(by\b.*?\b(exact\s+[^;|]*?\?[A-Z]\w+|obtain\b[^;|]*?:=\s*\?[A-Z]\w+)")
    for i, l in enumerate(lines):
        m = nested.search(l)
        if m:
            warn.append(f"NESTED-HOLE line {i + 1}: `{m.group(1)[:60]}` inside a nested by - use `refine` or term-mode "
                        f"Exists.elim/congrArg (OM2/OM3 lost `hreal`; OM6A/B: synthesize placeholder)")
    holes = set(re.findall(r"\?([A-Z]\w+)", body))
    for f, (hole_prefix, keys) in KEY.items():
        if any(h.startswith(hole_prefix) for h in holes) and not any(k in body for k in keys):
            warn.append(f"READY-FILE graph/{f} closes or reduces your ?{hole_prefix}* hole(s); the shot uses none of {keys}")
    return refuse, warn


def pin_absent(path):
    try:
        out = subprocess.run([sys.executable, "-I", os.path.join(G, "pin_index.py"), "file", path],
                             capture_output=True, text=True, timeout=60, encoding="utf-8").stdout
    except Exception:
        return []
    m = re.search(r"^ABSENT \d+: (.*)$", out, re.M)
    names = m.group(1).split() if m else []
    return [n for n in names if not n.startswith(("OAI.", "TauCeti.", "FullBSD", "Q4aProof", "WeierstrassCurve.Affine.Rat."))]


def selftest():
    dup = "theorem a_b : True := trivial\ntheorem a_b : True := trivial\n"
    ubd = "theorem c_d : True := by\n  exact e_f\ntheorem e_f : True := trivial\n"
    ok_ = "theorem e_f : True := trivial\ntheorem c_d : True := e_f\n-- e_f mentioned in a comment above? fine\n"
    rdy = "theorem t : True := by\n  refine ?Q4a_add_formula_reduces\n"
    r1, _ = check(dup); r2, _ = check(ubd); r3, w3 = check(ok_); r4, w4 = check(rdy)
    nh_bad = "theorem t : True := by\n  have h : P := (by obtain ⟨t, ht⟩ : Q := ?Q2a_x; exact ht); exact h\n"
    nh_bad2 = "theorem t : True := by\n  have h : P := (by rw [a]; exact Exists.elim (?Q2a_y : Q) (fun t ht => ?Q2a_z)); exact h\n"
    nh_ok = "theorem t : True := by\n  have h : P := (by rw [a]; refine Exists.elim (?Q2a_y : Q) (fun t ht => ?Q2a_z)); exact h\n"
    nh_alt = "theorem t : True := by\n  refine f (by first | exact g | refine ?Q4a_Zp_inducing) x\n"   # OM6C:4189 false hit
    _, w5 = check(nh_bad); _, w6 = check(nh_bad2); _, w7 = check(nh_ok + nh_alt)
    ok = [any("DUPLICATE" in x for x in r1), any("USE-BEFORE-DECL e_f" in x for x in r2), not r3 and not w3,
          not r4 and any("READY-FILE" in x for x in w4),
          any("NESTED-HOLE" in x for x in w5), any("NESTED-HOLE" in x for x in w6), not any("NESTED-HOLE" in x for x in w7)]
    print(f"selftest {sum(ok)}/{len(ok)}")
    return all(ok)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    p = sys.argv[1]
    if not os.path.isabs(p) and not os.path.exists(p):
        p = os.path.join(D, p)
    refuse, warn = check(open(p, encoding="utf-8", errors="replace").read())
    warn += [f"PIN-ABSENT {n}" for n in pin_absent(p)]
    # NAME REUSE (LAW ZERO, 12-21 18:32: new S1-S3 overwrote the 13:xx S1-S3): an archived shot with this name but
    # different content means this name already belonged to an earlier shot - pick a fresh prefix
    import hashlib
    arch = os.path.join(G, "shot_archive")
    stem = os.path.basename(p)[:-len(".lean")]
    cur = hashlib.sha256(open(p, "rb").read()).hexdigest()[:12]
    if os.path.isdir(arch):
        olds = [f for f in os.listdir(arch) if f.startswith(stem + ".") and f.endswith(".lean") and cur not in f]
        if olds:
            warn.append(f"NAME-REUSE {stem}: {len(olds)} earlier shot(s) with this name are archived in graph/shot_archive/ "
                        f"- use a fresh name so SHOTLOG and logs stay unambiguous")
    for r in refuse:
        print("REFUSE", r)
    for w in warn:
        print("WARN  ", w)
    print(f"FIRE GATE {os.path.basename(p)}: {'REFUSED' if refuse else 'FIRE'} ({len(refuse)} refuse, {len(warn)} warn)")
    sys.exit(1 if refuse else 0)
