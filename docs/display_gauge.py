"""display_gauge.py - is the BSD estate shown at full CONCEPTUAL power on its public page? One call, seconds.

/kbk process 2026-12-26 r1 (operator: "making sure this all results in my work finally being displayed properly to the
public"). session_repo_census.py matches wins by NUMBER and read 0 of 0 for this session; the operator's charge was that
counts are the wrong measure ("dont go just by count go also by CONCEPT"). This gauge measures CONCEPTS: for each of the
nine concepts in FULL-POWER.md it asks two questions of the public page -
  NAMED  : is the concept said in plain words (a phrase regex a stranger would recognise)?
  BACKED : is its kernel name (the theorem a referee would open) cited on the page?
and it counts the SINS from REVIEW.md that are still live on the page (rank-0 rationality called open, the inflated
declaration count, the jargon-only lattice row, novelty frozen at 12-23, the dropped p = 1 mod N hypothesis).
It also prints the live campaign line (wilder bsd-congruent-567) so every later round sees box + gate in the same call.

  python display_gauge.py [PAGE.md ...]        default: C:/vw/wbsd15/README.md and paper/MANUSCRIPT.md
  python display_gauge.py --selftest           positive + negative controls
Exit 0 always; the score is the output. Stdlib only."""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = "C:/Users/jared/Local Sites/woocommerce-enterprise"
DEFAULT = ["C:/vw/wbsd15/README.md", "C:/vw/wbsd15/paper/MANUSCRIPT.md"]

# (id, concept, plain-words regex (any), kernel names (any))
CONCEPTS = [
    ("K1", "the shape: the modern BSD programme (modular symbols + Selmer/Iwasawa + p-adic L) in one kernel",
     [r"three pillars", r"modern (programme|program) (for|of) (the )?(Birch|BSD)", r"Mazur (programme|program)"],
     ["fullBSD_iff_core_bad"]),
    ("K2", "rank-0 rationality L(E,1)/Omega in Q for EVERY curve, proved",
     [r"rational for every elliptic curve", r"for every (elliptic )?curve[^.\n]{0,80}L\(E,\s?1\)\s*/\s*\\?Omega[^.\n]{0,40}(rational|\\in\s*\\mathbb\s*Q)",
      r"rank[- ]0 rationality[^.\n]{0,60}(proved|kernel-proved|is a theorem)"],
     ["LC_rank0_value_den_all"]),
    ("K3", "the analytic side as one modular form's moments (rank = first nonvanishing moment)",
     [r"first \$?n\$? with \$?M_n", r"moments? of (the|one) (newform|modular form)", r"no \$?L\$?-function in it"],
     ["LC_L_leading_integral", "LC_rank_eq_first_moment"]),
    ("K4", "the Dec 2-3 rank-two certificates are the same idea as the general moment theorem",
     [r"same (integral|idea)[^.\n]{0,80}(moment|M_2|LC_L_leading_integral)", r"special case of[^.\n]{0,60}(moment|LC_L_leading_integral)"],
     ["certified_second_moment"]),
    ("K5", "the algebraic side unconditional: descent sequence, control theorem, Euler characteristic",
     [r"descent sequence", r"control theorem"],
     ["mazur_euler", "SEL1"]),
    ("K6", "the p-part deduced from the Iwasawa main conjecture, with its seams named",
     [r"main conjecture"],
     ["end_to_end_p_part", "I149"]),
    ("K7", "the frontier placed exactly: rank >= 2 is where human mathematics and OpenAI (corank <= 1) both stop",
     [r"corank", r"where (all known|human) mathematics (stops|stop)"],
     ["OM216a"]),
    ("K8", "a specification science: false / vacuous / circular statements caught, including its own",
     [r"(circular|vacuous)", r"false as (written|formalized)"],
     ["fc_modularity_false"]),
    ("K9", "the congruent number problem: n = 5, 6, 7 mod 8 from the parity theorem",
     [r"congruent number"],
     ["LC_parity_of_rank", "congruent_of_mod8"]),
]

SINS = [
    ("S1", "rank-0 rationality still called open / a hypothesis",
     r"(What is left is[^.\n]{0,80}L\(E,1\)/\\Omega\\in\\mathbb Q|rank 0: \$L\(E,1\)/\\Omega_E\\in\\mathbb Q\$ \| published|Rank-0 rationality now rests on one classical statement)"),
    ("S2", "the inflated declaration count (one lemma printed in 1,511 files) as a headline",
     r"11,423 declarations"),
    ("S3", "the lattice row in jargon only (no plain rank-0 rationality sentence beside it)",
     r"The rank-0 lattice comparison, in both signs"),
    ("S4", "novelty search frozen at 23 December",
     r"search of the public record on 23 December 2026"),
    ("S5", "LC_manin_drinfeld prose without its p = 1 mod N hypothesis",
     r"Every cusp maps to a torsion point of \$\\mathbb C/L\$ of order dividing \$a_p-\(p\+1\)\$ \(`LC_manin_drinfeld`\)"),
]


def gauge(text):
    rows, named, backed = [], 0, 0
    for cid, label, rx, names in CONCEPTS:
        n = any(re.search(r, text, re.I) for r in rx)
        b = any(k in text for k in names)
        named += n
        backed += b
        rows.append((cid, n, b, label))
    sins = [(sid, label) for sid, label, rx in SINS if re.search(rx, text)]
    return rows, named, backed, sins


def campaign_line():
    try:
        r = subprocess.run([sys.executable, os.path.join(REPO, "oracle/tools/wilder/wilder.py"), "status", "--slug",
                            "bsd-congruent-567"], capture_output=True, text=True, timeout=60, cwd=REPO,
                           encoding="utf-8", errors="replace")
        gate = next((ln for ln in r.stdout.splitlines() if ln.startswith("gate:")), "gate: ?")
        st = json.loads(gate[5:])
        rnd = re.findall(r'"round": (\d+)', r.stdout)
        return "CAMPAIGN bsd-congruent-567 round %s solved=%s met=%d missing=%d" % (
            rnd[-1] if rnd else "0", st.get("solved"), len(st.get("met", [])), len(st.get("missing", [])))
    except Exception as e:   # the gauge never fails on the campaign line
        return "CAMPAIGN status unavailable (%s)" % type(e).__name__


def main(pages, json_out=None):
    total = 0
    js = {}
    for p in pages:
        t = open(p, encoding="utf-8", errors="replace").read()
        rows, named, backed, sins = gauge(t)
        key = "readme" if p.endswith("README.md") else "paper" if p.endswith("MANUSCRIPT.md") else os.path.basename(p)
        js[key] = {"named": named, "backed": backed, "sins_live": len(sins),
                   "score": named + backed - len(sins)}
        print("PAGE %s  NAMED %d/9  BACKED %d/9  SINS LIVE %d/%d" % (p, named, backed, len(sins), len(SINS)))
        for cid, n, b, label in rows:
            print("  %s %s %s  %s" % (cid, "NAMED " if n else "silent", "backed" if b else "------", label))
        for sid, label in sins:
            print("  SIN %s live: %s" % (sid, label))
        total += named
    print(campaign_line())
    if json_out:
        json.dump(js, open(json_out, "w", encoding="utf-8"), indent=1)
        print("JSON %s" % json_out)
    return 0


def selftest():
    good = ("The three pillars are in the kernel. L(E,1)/Omega is rational for every elliptic curve over Q "
            "(LC_rank0_value_den_all). The rank is the first $n$ with $M_n\\ne0$ (LC_rank_eq_first_moment). "
            "certified_second_moment is the same integral as M_2 of LC_L_leading_integral. The descent sequence and the "
            "control theorem (mazur_euler). The main conjecture (end_to_end_p_part). Selmer corank (OM216a). "
            "Statements found circular were refuted; fc_modularity_false. The congruent number problem: LC_parity_of_rank. "
            "fullBSD_iff_core_bad.")
    rows, named, backed, sins = gauge(good)
    assert named == 9 and backed == 9 and not sins, (named, backed, sins)
    bad = ("**1,432 distinct theorems, 11,423 declarations**. The rank-0 lattice comparison, in both signs. "
           "A search of the public record on 23 December 2026 found nothing.")
    rows, named, backed, sins = gauge(bad)
    assert named == 0 and backed == 0 and {s for s, _ in sins} == {"S2", "S3", "S4"}, (named, backed, sins)
    print("SELFTEST 2/2 PASS (positive: 9/9 named + backed, 0 sins; negative: 0/9, sins S2 S3 S4 caught)")
    return 0


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    jo = sys.argv[sys.argv.index("--json") + 1] if "--json" in sys.argv else None
    args = [a for i, a in enumerate(sys.argv[1:], 1) if not a.startswith("--") and sys.argv[i - 1] != "--json"]
    sys.exit(main(args or DEFAULT, jo))
