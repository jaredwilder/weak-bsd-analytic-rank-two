"""mk_bundle.py - one file holding every kernel-clean LC lemma, deduped by name, in dependency order.

  python -u LC/mk_bundle.py                      -> writes LC/bundle_inner.lean (theorems only, no namespace lines)
  python -u LC/mk_bundle.py NEW.lean OUT.lean    -> OUT = namespace + bundle + NEW's text + end + #print axioms for
                                                    every theorem NEW declares (a probe body for LC/lc_probe.sh)
Each new lemma is written against the bundle, probed in about 40 s, and joins the bundle once clean (add its probe
file to ORDER).  usage: run from solve-strongbsd-20261221.
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install

ORDER = ["ode", "real", "pair", "ratio", "conj2", "treal", "realb", "rode", "tail", "tail2", "along", "branch",
         "tend", "pole", "poletop", "reflect", "split", "rper", "cyclic", "tcont", "curvewp", "turnmc", "offmc",
         "sign"]
EXTRA = "LC/bundle_extra.txt"   # one probe name per line, appended as new lemmas come back clean


def bundle():
    names_seen, out = [], []
    order = list(ORDER)
    if os.path.exists(EXTRA):
        order += [l.strip() for l in io.open(EXTRA, encoding="utf-8") if l.strip()]
    for n in order:
        p = "LC/probe_%s.lean" % n
        if not os.path.exists(p):
            raise SystemExit("MISSING " + p)
        names, blocks = lc_install.lemmas(io.open(p, encoding="utf-8").read())
        for nm in names:
            if nm not in names_seen:
                names_seen.append(nm)
                out.append(blocks[nm])
    return names_seen, "\n".join(out)


if __name__ == "__main__":
    names, text = bundle()
    if len(sys.argv) == 1:
        io.open("LC/bundle_inner.lean", "w", encoding="utf-8", newline="\n").write(text)
        print("BUNDLE %d theorems: %s" % (len(names), " ".join(names)))
        sys.exit(0)
    new = io.open(sys.argv[1], encoding="utf-8").read()
    newnames = re.findall(r"^theorem (\w+)", new, flags=re.M)
    dup = [n for n in newnames if n in names]
    if dup:
        sys.exit("REFUSED: already in the bundle: %s" % dup)
    out = ("namespace FullBSDQ.LC\n\n" + text + "\n" + new.strip("\n") + "\n\nend FullBSDQ.LC\n\n" +
           "".join("#print axioms FullBSDQ.LC.%s\n" % n for n in newnames))
    io.open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE %s  bundle=%d  new=%s" % (sys.argv[2], len(names), " ".join(newnames)))
