"""lc_install.py - install probed lemmas into the whole proof (kbk process, 615217b5, 12-24).

  python LC/lc_install.py BASE_fullBSD_Q.lean NEW_fullBSD_Q.lean LC/probe_body.lean [--skip name1,name2]
Takes the theorems between `namespace FullBSDQ.LC` and `end FullBSDQ.LC` in the probe body, renames each
`theorem <n>` to `theorem LC_<n>` (and every reference to it inside the body), drops the ones already present in BASE
(or named in --skip), and inserts the rest directly above the frozen theorem's own `set_option ... in` line.
Refuses an existing NEW, a missing marker, or a body with no new theorem.  The frozen statement is not touched.
After this call: tag the theorem with the Edit tool (the /solve hook only sees Edit/Write), add the `have`s in the
hole, then fire ONCE with graph/om_fire.sh.
  python LC/lc_install.py --selftest
"""
import io, os, re, sys

MARK = "set_option maxHeartbeats 1600000 in\n-- FROZEN"


def lemmas(body):
    a = body.index("namespace FullBSDQ.LC") + len("namespace FullBSDQ.LC")
    b = body.index("end FullBSDQ.LC")
    inner = body[a:b].strip("\n")
    names = re.findall(r"^theorem (\w+)", inner, flags=re.M)
    # split into blocks, each starting at its docstring (or the theorem line)
    starts = []
    for m in re.finditer(r"^theorem (\w+)", inner, flags=re.M):
        s = m.start()
        d = inner.rfind("/--", 0, s)
        if d != -1 and inner[d:s].count("-/") == 1 and inner[d:s].rstrip().endswith("-/"):
            s = d
        starts.append((m.group(1), s))
    blocks = {}
    for i, (n, s) in enumerate(starts):
        e = starts[i + 1][1] if i + 1 < len(starts) else len(inner)
        blocks[n] = inner[s:e].rstrip() + "\n"
    return names, blocks


def rename(text, names):
    for n in names:
        text = re.sub(r"(?<![\w.])%s(?![\w])" % re.escape(n), "LC_" + n, text)
    return text


def install(base_text, body, skip=()):
    if base_text.count(MARK) != 1:
        raise SystemExit("REFUSED: marker count %d (want 1)" % base_text.count(MARK))
    names, blocks = lemmas(body)
    new = [n for n in names if ("theorem LC_%s " % n) not in base_text and n not in skip]
    if not new:
        raise SystemExit("REFUSED: no new theorem to install")
    text = "\n".join(rename(blocks[n], names) for n in new) + "\n"
    return base_text.replace(MARK, text + MARK), new


def selftest():
    base = "x\n" + MARK + " y\ntheorem fullBSD_Q : T := by\n  show T\n"
    body = ("namespace FullBSDQ.LC\n\n/-- a -/\ntheorem foo : A := by\n  trivial\n\n/-- b -/\ntheorem bar : B := by\n"
            "  exact foo.elim\n\nend FullBSDQ.LC\n#print axioms FullBSDQ.LC.bar\n")
    out, new = install(base, body)
    ok = [new == ["foo", "bar"], "theorem LC_foo : A" in out, "exact LC_foo.elim" in out,
          out.index("theorem LC_bar") < out.index(MARK), "theorem fullBSD_Q : T := by" in out,
          "#print" not in out]
    out2, new2 = install(out, body.replace("theorem bar", "theorem baz"))
    ok.append(new2 == ["baz"])
    try:
        install(out, body); ok.append(False)
    except SystemExit:
        ok.append(True)
    print("SELFTEST %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    a = sys.argv[1:]
    if "--selftest" in a:
        sys.exit(selftest())
    base, new, body = a[0], a[1], a[2]
    skip = a[a.index("--skip") + 1].split(",") if "--skip" in a else ()
    if os.path.exists(new):
        sys.exit("REFUSED: %s exists" % new)
    out, names = install(io.open(base, encoding="utf-8").read(), io.open(body, encoding="utf-8").read(), skip)
    io.open(new, "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE %s  installed: %s" % (new, ", ".join("LC_" + n for n in names)))
