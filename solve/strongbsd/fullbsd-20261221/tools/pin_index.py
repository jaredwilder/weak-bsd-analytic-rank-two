"""Declaration index of OpenAI's PINNED Mathlib (d13f23b7) built on this PC, no box (/kbk process round 4).

  python -I graph/pin_index.py build <mathlib_d13f23b.tar.gz>   # stream the source tarball (codeload, 24 MB, ~7 s download)
  python -I graph/pin_index.py check NAME [NAME ...]           # FOUND full / FOUND as last part / ABSENT
Writes graph/.mathlib_d13f23b.idx (one full declaration name per line, namespaces resolved).
Get the tarball: curl -sSL -o mathlib_d13f23b.tar.gz https://codeload.github.com/leanprover-community/mathlib4/tar.gz/d13f23b723b8a846827a245b89c10fc7d3f11612
ABSENT from Mathlib can still be an OAI or TauCeti name: those go to the box line of prefire_names.py.
"""
import os, re, sys, tarfile

sys.stdout.reconfigure(encoding="utf-8")
HERE = os.path.dirname(os.path.abspath(__file__))
IDX = os.path.join(HERE, ".mathlib_d13f23b.idx")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|opaque|axiom|irreducible_def)\s+([^\s(:{\[⦃]+)")
NS = re.compile(r"^\s*namespace\s+(\S+)")
END = re.compile(r"^\s*end\s+(\S+)\s*$")
SEC = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")


KEEP = ("/Mathlib/", "/src/Init/", "/src/Std/", "/src/Lean/", "/Batteries/")


def real_theorem_start(txt):
    """offset of the REAL `theorem fullBSD_Q` (line start, outside /- -/ blocks; docstrings may quote it)"""
    inside, pos = False, 0
    for ln in txt.splitlines(keepends=True):
        st = ln.strip()
        if not inside and st.startswith("/-"):
            inside = not st.endswith("-/") or st == "/-"
        elif inside and st.endswith("-/"):
            inside = False
        elif not inside and re.match(r"(set_option .* in\s*)?theorem fullBSD_Q", ln):
            return pos
        pos += len(ln)
    return 0


def build(*tgzs):
    names = set()
    n_files = 0
    for tgz in tgzs:
      with tarfile.open(tgz, "r:gz") as tf:
        for m in tf:
            if not (m.isfile() and m.name.endswith(".lean") and any(k in "/" + m.name for k in KEEP)):
                continue
            n_files += 1
            txt = tf.extractfile(m).read().decode("utf-8", "replace")
            txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            txt = re.sub(r"--[^\n]*", "", txt)
            stack = []           # one entry per scope component: ("ns", "A"), ("ns", "B") for `namespace A.B`
            for ln in txt.splitlines():
                mm = NS.match(ln)
                if mm:
                    stack.extend(("ns", c) for c in mm.group(1).split("."))
                    continue
                if re.match(r"^\s*end\s*$", ln):
                    if stack:
                        stack.pop()
                    continue
                mm = SEC.match(ln)
                if mm and not DECL.match(ln):
                    stack.append(("sec", mm.group(1)))
                    continue
                mm = END.match(ln)
                if mm:
                    k = len(mm.group(1).split("."))
                    del stack[max(0, len(stack) - k):]
                    continue
                mm = DECL.match(ln)
                if mm:
                    d = mm.group(2)
                    if d.startswith("_root_."):
                        full = d[len("_root_."):]
                    else:
                        pre = ".".join(x[1] for x in stack if x[0] == "ns")
                        full = f"{pre}.{d}" if pre else d
                    names.add(full)
                    if mm.group(1) in ("structure", "class", "inductive"):
                        names.add(full + ".mk")
                        cur_struct = full
                    else:
                        cur_struct = None
                    continue
                if ln.startswith("  ") and locals().get("cur_struct"):
                    fm = re.match(r"^\s+(?:protected\s+)?([a-zA-Z_][\w']*)\s*(?:\{[^}]*\}\s*)?(?:\([^)]*\)\s*)*:", ln)
                    if fm:
                        names.add(f"{cur_struct}.{fm.group(1)}")
                elif ln.strip() and not ln.startswith(" "):
                    cur_struct = None
    open(IDX, "w", encoding="utf-8").write("\n".join(sorted(names)))
    print(f"indexed {len(names)} declarations from {n_files} Mathlib files -> {IDX}")


def file_opens(txt):
    """namespaces a shot can reach names through: its `open` lines and its `namespace` lines (with all prefixes)"""
    opens = set()
    for ln in txt.splitlines():
        m = re.match(r"^\s*open\s+(?:scoped\s+)?([^\n]+?)(?:\s+in)?\s*$", ln)
        if m:
            for w in m.group(1).split():
                if w[0].isupper() or w.startswith("_root_"):
                    opens.add(w.replace("_root_.", ""))
        m = re.match(r"^\s*namespace\s+(\S+)", ln)
        if m:
            parts = m.group(1).split(".")
            opens.update(".".join(parts[:i]) for i in range(1, len(parts) + 1))
    ext = set()
    for o in opens:           # an opened namespace nested in another opened one (open WeierstrassCurve; Affine.Point)
        for p in opens:
            ext.add(f"{p}.{o}")
    return sorted(opens | ext)


def load():
    full = set(open(IDX, encoding="utf-8").read().split())
    last = {}
    for f in full:
        last.setdefault(f.split(".")[-1], []).append(f)
    return full, last


ADD = [("AddCommGroup", "CommGroup"), ("AddSubgroup", "Subgroup"), ("AddSubmonoid", "Submonoid"),
       ("AddMonoidHom", "MonoidHom"), ("AddCommMonoid", "CommMonoid"), ("AddMonoid", "Monoid"),
       ("AddGroup", "Group"), ("add", "mul"), ("zero", "one"), ("neg", "inv"), ("sum", "prod"), ("nsmul", "pow"),
       ("sub", "div"), ("Add", "Mul")]


NSMAP = {"AddCommGroup": "CommGroup", "AddSubgroup": "Subgroup", "AddSubmonoid": "Submonoid",
         "AddMonoidHom": "MonoidHom", "AddCommMonoid": "CommMonoid", "AddMonoid": "Monoid", "AddGroup": "Group"}
WORD = {"add": "mul", "zero": "one", "neg": "inv", "sum": "prod", "nsmul": "pow", "sub": "div", "abs": "mabs"}


def to_mul(name):
    """to_additive in reverse, by whole tokens (namespace segments, then underscore words of the last part)"""
    parts = name.split(".")
    last = "_".join(WORD.get(w, w) for w in parts[-1].split("_"))
    last = last.replace("_pos", "_one_lt").replace("_nonneg", "_one_le") if last.startswith("mabs") else last
    parts = [NSMAP.get(x, x) for x in parts[:-1]] + [last]
    return ".".join(parts)


def verdict(name, full, last, opens=()):
    if name in full:
        return "FOUND", name
    for o in opens:
        if f"{o}.{name}" in full:
            return "FOUND", f"{o}.{name} (via open {o})"
    td = name.replace("WithTop", "WithBot@").replace("WithBot@", "WithBot") if "WithTop" in name else name.replace("WithBot", "WithTop")
    td = "_".join({"top": "bot", "bot": "top"}.get(w, w) for w in td.split("_"))
    if td != name and td in full:
        return "FOUND", f"{name} (to_dual of {td})"
    tm = to_mul(name)
    if tm != name and (tm in full or any(f"{o}.{tm}" in full for o in opens)):
        return "FOUND", f"{name} (to_additive of {tm})"
    lp = name.split(".")[-1]
    if lp in last:
        # exists only under other namespaces: a bare call is rejected by the kernel, a dot-call works only
        # when the receiver's type is one of these namespaces
        return "NAMESPACED-ONLY", ", ".join(sorted(last[lp])[:4])
    return "ABSENT", ""


if __name__ == "__main__":
    if sys.argv[1] == "build":
        build(*sys.argv[2:])
    elif sys.argv[1] == "check":
        full, last = load()
        for n in sys.argv[2:]:
            v, w = verdict(n, full, last)
            print(f"{v:19} {n}  {w}")
    elif sys.argv[1] == "file":
        full, last = load()
        txt = open(sys.argv[2], encoding="utf-8").read()
        opens = file_opens(txt)
        own = set()            # declarations made in the shot file itself, with their namespaces
        stack = []
        for ln in re.sub(r"/-.*?-/", "", txt, flags=re.S).splitlines():
            mm = NS.match(ln)
            if mm:
                stack.append(mm.group(1)); continue
            mm = END.match(ln)
            if mm and stack and stack[-1] == mm.group(1):
                stack.pop(); continue
            mm = DECL.match(ln)
            if mm:
                d = mm.group(2); pre = ".".join(stack)
                for k in range(len(stack) + 1):
                    own.add(".".join(stack[k:] + [d]) if stack[k:] else d)
        full = full | own
        body = txt[real_theorem_start(txt):]
        body = re.sub(r"--[^\n]*", "", body)
        q = sorted(set(re.findall(r"(?<![\w'.])((?:[A-Z][\w']*\.)+[a-z][\w']*)(?![\w'])", body)))
        q = [n for n in q if len(n.split(".")[0]) > 1 and not n.endswith(".lean")]   # E.period etc. are local dot-calls
        res = {}
        for n in q:
            res.setdefault(verdict(n, full, last, opens)[0], []).append(n)
        print(f"opens resolved: {len(opens)}, names checked: {len(q)}")
        for k in ("FOUND", "NAMESPACED-ONLY", "ABSENT"):
            print(f"{k} {len(res.get(k, []))}" + ("" if k == "FOUND" else f": {' '.join(res.get(k, []))}"))
        # 12-22 /kbk process: bare lemma names (no namespace) slipped past the dotted check - 4 of 4 dead fires
        # (hasProd_one_of_tendsto, analyticOnNhd_univ_iff_differentiable, ...). Check every snake_case name used
        # bare that the shot does not bind itself.
        bound = set(re.findall(r"(?:\bhave|\bfun|\bintro|\bwith|\bset|\bobtain|\blet|⟨|\|)\s*([A-Za-z_][\w']*)", body))
        bound |= set(re.findall(r"⟨([^⟩]*)⟩", body) and [w for g in re.findall(r"⟨([^⟩]*)⟩", body)
                                                           for w in re.findall(r"[A-Za-z_][\w']*", g)])
        # 12-22 /kbk process r1 (solve 3): `?leading_value_modular_symbols` is a named Lean hole, not a library name -
        # the gate held 4 of 8 shots on it (fire97). A name right after `?` (hole) or `case` (its branch) is the shot's own.
        bound |= set(re.findall(r"\bcase\s+([A-Za-z_][\w']*)", body))
        bare = sorted({n for n in re.findall(r"(?<![\w'.?])([a-z][a-zA-Z0-9]*(?:_[A-Za-z0-9']+){2,})(?![\w'.])", body)
                       if n not in bound and n not in own})
        bres = {}
        for n in bare:
            v = verdict(n, full, last, opens)[0]
            bres.setdefault(v, []).append(n)
        print(f"BARE names checked: {len(bare)}")
        for k in ("NAMESPACED-ONLY", "ABSENT"):
            print(f"BARE-{k} {len(bres.get(k, []))}: {' '.join(bres.get(k, []))}")
    if False:
        for n in []:
            v, w = None, None
            print(f"{v:19} {n}  {w}")
