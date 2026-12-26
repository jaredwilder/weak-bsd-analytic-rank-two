"""heavy_coverage.py - every weight-4/5 concept of the estate (concepts-strong.md + concepts-weak.md) against the public page.

/kbk 12-26 after "Remember the big goal": display_gauge.py measures the nine ideas Claude chose; the big goal is the FULL
estate. This reads both concept tables (203 rows), keeps weight >= 4, pulls the backticked Lean / file names from each
row, and asks whether ANY of them appears on the page (backed) and whether the row's bold concept title words appear
(named, loose). Prints MISSING rows first - the concepts the public still cannot see.

  python heavy_coverage.py [PAGE.md] [--min 4]
Stdlib only; seconds."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(encoding="utf-8")


def rows():
    out = []
    for f in ("concepts-strong.md", "concepts-weak.md"):
        for ln in open(os.path.join(HERE, f), encoding="utf-8"):
            if not ln.startswith("|") or ln.startswith("|---") or ln.startswith("| #"):
                continue
            cells = [c.strip() for c in ln.strip().strip("|").split("|")]
            if len(cells) < 6:
                continue
            wt = next((int(c) for c in cells[5:8] if re.fullmatch(r"[1-5]", c)), None)
            if wt is None:
                continue
            names = set(re.findall(r"`([^`]{3,80})`", ln))
            names = {n.split("/")[-1].replace(".lean", "") for n in names if not n.startswith(("python", "oracle/"))}
            # a row is also backed by any file its receipt cell names (.lean / .log), linked on the page by its basename
            names |= set(re.findall(r"([A-Za-z0-9_\-]+\.(?:lean|log))", cells[4] if len(cells) > 4 else ""))
            out.append({"src": f[9:15], "id": cells[0], "title": re.sub(r"\*", "", cells[1]), "wt": wt, "names": names})
    return out


def main():
    page = next((a for a in sys.argv[1:] if not a.startswith("--")), "C:/vw/wbsd15/README.md")
    mn = int(sys.argv[sys.argv.index("--min") + 1]) if "--min" in sys.argv else 4
    t = open(page, encoding="utf-8").read()
    low = t.lower()
    heavy = [r for r in rows() if r["wt"] >= mn]
    miss, part, ok = [], [], []
    for r in heavy:
        backed = any(n in t for n in r["names"])
        words = [w for w in re.findall(r"[A-Za-z][A-Za-z\-]{4,}", r["title"]) if w.lower() not in
                 ("every", "curve", "curves", "theorem", "proof", "proved", "whole", "first", "their", "which", "kernel")]
        named = bool(words) and sum(w.lower() in low for w in words) >= max(1, int(0.6 * len(words)))
        (ok if backed and named else part if backed or named else miss).append((r, backed, named))
    print("PAGE %s  heavy concepts (weight >= %d): %d  | named+backed %d | partial %d | MISSING %d"
          % (page, mn, len(heavy), len(ok), len(part), len(miss)))
    for r, b, n in miss:
        print("  MISSING  w%d %-6s %-5s %s   names=%s" % (r["wt"], r["src"], r["id"], r["title"][:90], sorted(r["names"])[:4]))
    for r, b, n in part:
        print("  PARTIAL  w%d %-6s %-5s %s  (%s)" % (r["wt"], r["src"], r["id"], r["title"][:80], "backed" if b else "named"))


if __name__ == "__main__":
    main()
