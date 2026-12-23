#!/usr/bin/env python3
"""WO-1: arbitrary source mathematics -> a Source Mathematics Graph. No Lean yet.

Deterministic, $0, no model. Turns a paper, a LaTeX section, a markdown writeup or a
pasted theorem into typed nodes (definition / notation / assumption / theorem / lemma /
proposition / corollary / proof) with dependency edges, and every node keeps the EXACT
source bytes it came from.

REJECTED: `oracle/reality/sensors/parsefire_ninja/parsefire/document_graph.py` -- it builds
a SECTION and CITATION graph (which reference was cited from Methods vs Results). That is a
bibliographic view of a document; it has no notion of a definition, a hypothesis, or "this
proof uses that lemma". Different graph over the same bytes.

EXTENDS: `oracle/lean-forge/ingest.py` -- it already pulls theorem statements and formulas
out of markdown assets, and its statement regexes are the seed for the ones here. What it
emits is a FLAT JSONL list: no dependency edges, no definitions or notation, no assumptions,
and no byte spans, so nothing downstream can prove that a node's text is what the source
actually said. WO-1 needs the graph and the provenance, so this is a new module rather than
a flag on that one.

USE: `parsefire` for the PDF/TEI/JATS front end. This module takes TEXT. A PDF becomes text
through parsefire's readers and then comes here; re-implementing PDF extraction would be the
reinvention this estate keeps paying for.

⛔ PROVENANCE IS THE POINT. Every node stores (start, end) byte offsets into the exact input
and the sha256 of that slice. A later stage claims "this Lean statement means that source
theorem"; without a byte-exact anchor, that claim cannot be audited and the semantic court
is grading prose against prose.

⛔ WHAT THIS DOES NOT DO. It does not decide meaning, does not touch Lean, and does not
guess at a dependency it cannot see. An edge exists only when the source names the target --
a `\\ref`/`\\cref` label, or a textual "by Lemma 3.2". Inferred mathematical dependency is a
later stage's job with a court attached.

    python -m oracle.frontier_formalizer.source_graph --selftest
    python -m oracle.frontier_formalizer.source_graph --in paper.tex --out graph.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

SCHEMA = "oracle.frontier-formalizer.source-graph.v1"

#: node kinds. `proof` is a node, not an attribute, because a proof has its own source span
#: and its own outgoing dependencies, which is exactly what the blueprint stage consumes.
KINDS = {"definition", "notation", "assumption", "theorem", "lemma", "proposition",
         "corollary", "claim", "remark", "example", "proof"}

#: LaTeX environment name -> node kind. Unknown environments are ignored rather than guessed.
ENV_KIND = {
    "definition": "definition", "defn": "definition", "define": "definition",
    "notation": "notation", "convention": "notation",
    "assumption": "assumption", "hypothesis": "assumption", "standing": "assumption",
    "theorem": "theorem", "thm": "theorem",
    "lemma": "lemma", "lem": "lemma",
    "proposition": "proposition", "prop": "proposition",
    "corollary": "corollary", "cor": "corollary",
    "claim": "claim", "remark": "remark", "rmk": "remark",
    "example": "example", "ex": "example",
    "proof": "proof",
}

#: ⛔ THE REGEX MUST BE BUILT FROM THE RECOGNISED NAMES, NOT FROM [A-Za-z*]+.
#: Measured 2026-08-28 on arXiv:2110.01376, which plainly contains `\begin{theorem}` and
#: `\begin{proof}` and yielded ZERO nodes. A generic name class matched `\begin{document}`
#: first, and its non-greedy body ran to `\end{document}`, so `finditer` resumed past the
#: whole paper: the outer environment ate every inner one. Restricting the alternation to
#: environments we actually recognise means `document`, `abstract`, `align*` and
#: `thebibliography` never match, and the statements inside them are seen.
def _env_regex(names):
    alt = "|".join(sorted((re.escape(n) for n in names), key=len, reverse=True))
    return re.compile(
        r"\\begin\{(?P<env>" + alt + r")\}(?P<opt>\s*\[(?P<name>[^\]]*)\])?"
        r"(?P<body>.*?)\\end\{(?P=env)\}", re.S)


#: `\newtheorem{env}[shared]{Display}`, `\newtheorem*{env}{Display}`
_NEWTHM_RE = re.compile(r"\\newtheorem\*?\{([^}]+)\}(?:\[[^\]]*\])?\{([^}]*)\}")
#: `\declaretheorem[opts]{env}` (thmtools) -- the kind comes from the env name itself
_DECLTHM_RE = re.compile(r"\\declaretheorem(?:\[[^\]]*\])?\{([^}]+)\}")


def discover_environments(raw: str, extra: list[str] | None = None) -> dict:
    """The paper's own theorem vocabulary, read from its preamble. Never guessed.

    Real papers rename everything: Rubin declares `\newtheorem*{maintheorem}{Main Theorem}`
    and `\newtheorem*{RubinsTheorem}{Rubin's Theorem}`; the container paper declares its
    environments with `\declaretheorem` in a SEPARATE file. A fixed name table finds none of
    them, so the mapping is taken from the source, mapping by the DISPLAY name where one is
    given and by the environment name otherwise.
    """
    env = dict(ENV_KIND)
    for text in [raw] + list(extra or []):
        for name, display in _NEWTHM_RE.findall(text):
            key = (display or name).strip().lower()
            kind = None
            for word, k in ENV_KIND.items():
                if word in key:
                    kind = k
                    break
            if kind is None and "problem" in key:
                kind = "claim"
            if kind:
                env[name.strip()] = kind
        for name in _DECLTHM_RE.findall(text):
            k = ENV_KIND.get(name.strip().rstrip("*").lower())
            if k:
                env[name.strip()] = k
    return env

#: markdown / plain-prose statement headers: "**Theorem 3.1.**", "Lemma 2 (Konig).", etc.
_MD_RE = re.compile(
    r"^[ \t]*(?:\*\*|__)?\s*(?P<kind>Definition|Notation|Assumption|Hypothesis|Theorem|Lemma|"
    r"Proposition|Corollary|Claim|Remark|Example|Proof)\s*"
    r"(?P<num>[0-9]+(?:\.[0-9]+)*)?\s*"
    r"(?:\((?P<name>[^)]*)\))?\s*(?:\*\*|__)?\s*[.:]?",
    re.M | re.I)

#: a real LaTeX document, as opposed to a pasted fragment or a markdown writeup
_LATEX_DOC_RE = re.compile(r"\\documentclass|\\begin\{document\}")

_LABEL_RE = re.compile(r"\\label\{([^}]+)\}")
_REF_RE = re.compile(r"\\(?:c|C|eq|auto|name)?ref\*?\{([^}]+)\}")
#: "by Lemma 3.2", "using Theorem 1", "from Proposition 4.5(b)"
_TEXTREF_RE = re.compile(
    r"\b(?:by|using|from|per|via|apply(?:ing)?|invoke|combining|together with)\s+"
    r"(Definition|Notation|Assumption|Theorem|Lemma|Proposition|Corollary|Claim)\s+"
    r"([0-9]+(?:\.[0-9]+)*)", re.I)


def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _clean(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def _node(kind, number, name, text, start, end, raw, label=None):
    body = raw[start:end]
    return {
        "kind": kind, "number": number, "name": name,
        "statement": _clean(text),
        "label": label,
        "provenance": {"start": start, "end": end, "sha256": _sha(body.encode("utf-8")),
                       "bytes": len(body.encode("utf-8"))},
    }


#: A definitional CUE plus an emphasised TERM. Mathematicians define in running prose far
#: more often than in a `definition` environment, and a formalizer handed a statement whose
#: vocabulary is undefined has to invent the definitions.
#:
#: MEASURED on arXiv:2408.08514 (hypergraph containers): the paper has ZERO definition
#: environments. It defines "(p,K)-uniformly-spread" and "(<=l)-graph" in one paragraph of
#: running text with \emph{}, and the capsule built from that graph asked a worker to
#: formalize a theorem about terms the capsule never defined.
_DEF_CUE = re.compile(
    r"\b(we say|is called|is said to be|we call|we define|define[sd]?\b|denote[sd]?\b|"
    r"we write|is denoted|we refer to|stands for|means that|by\s+\w+\s+we mean)\b",
    re.I)
_EMPH = re.compile(r"\\(?:emph|textit|textbf|defn|dfn)\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}")


#: Papers define their own term-marking macro. Rubin (arXiv:2203.05930) writes
#: \newword{locally moving} and \newword{Rubin action}; a hardcoded emph/textit/textbf
#: list finds NONE of its definitions, which is the same failure as assuming every paper
#: uses \begin{theorem}. So the macro set is DISCOVERED: any \newcommand or \def whose body
#: emphasises its argument is treated as a term marker, plus the usual suspects.
_EMPH_BASE = ("emph", "textit", "textbf", "defn", "dfn", "newword", "term", "define")
_NEWCMD_RE = re.compile(
    r"\\(?:newcommand|renewcommand|providecommand)\\*\{?\\([A-Za-z]+)\}?"
    r"(?:\[[^\]]*\])*\\s*\{(?P<body>[^{}]*(?:\{[^{}]*\}[^{}]*)*)\}")


def discover_emphasis_macros(raw, extra=None):
    """Term-marking macros this paper defines, plus the standard ones."""
    names = set(_EMPH_BASE)
    for text in [raw] + list(extra or []):
        for m in _NEWCMD_RE.finditer(text):
            body = m.group("body") or ""
            if any((chr(92) + k) in body
                   for k in ("emph", "textit", "textbf", "underline", "textsc", "bf", "it")):
                names.add(m.group(1))
    return names


def _emph_regex(names):
    alt = "|".join(sorted((re.escape(n) for n in names), key=len, reverse=True))
    return re.compile(r"\\(?:" + alt + r")\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}")


def _sentences(text):
    """Rough sentence split that does not break on abbreviations inside math."""
    out, buf, depth = [], [], 0
    i = 0
    while i < len(text):
        ch = text[i]
        buf.append(ch)
        if ch == "$":
            depth ^= 1
        elif ch == "." and not depth:
            nxt = text[i + 1] if i + 1 < len(text) else " "
            if nxt in " \n\t":
                out.append("".join(buf))
                buf = []
        i += 1
    if buf:
        out.append("".join(buf))
    return out


def extract_prose_definitions(raw, covered, emph_re=None):
    """Definition nodes stated in running text. Only where a CUE and a TERM co-occur.

    Deliberately conservative: an emphasised phrase alone is emphasis, not a definition, and
    a cue alone is prose. Requiring both is what keeps ordinary sentences out.
    """
    def inside(i):
        return any(a <= i < b for a, b in covered)

    nodes = []
    pos = 0
    for sent in _sentences(raw):
        start = raw.find(sent, pos)
        pos = start + len(sent) if start >= 0 else pos + len(sent)
        if start < 0 or inside(start):
            continue
        if not _DEF_CUE.search(sent):
            continue
        rx = emph_re if emph_re is not None else _EMPH
        terms = [t.strip() for t in rx.findall(sent) if t.strip()]
        if not terms:
            continue
        nodes.append(_node("definition", None, "; ".join(terms[:3]), sent,
                           start, start + len(sent), raw, None))
    return nodes


def extract_nodes(raw: str, env_map: dict | None = None,
                  emph_re=None) -> list[dict]:
    """LaTeX environments first, then markdown-style headers over the untouched regions."""
    nodes: list[dict] = []
    covered: list[tuple[int, int]] = []
    env_map = env_map if env_map is not None else discover_environments(raw)

    for m in _env_regex(env_map).finditer(raw):
        kind = env_map.get(m.group("env")) or ENV_KIND.get(m.group("env").rstrip("*").lower())
        if not kind:
            continue
        body = m.group("body")
        lab = _LABEL_RE.search(body)
        num = None
        nodes.append(_node(kind, num, (m.group("name") or None), body,
                           m.start(), m.end(), raw, lab.group(1) if lab else None))
        covered.append((m.start(), m.end()))

    def inside(i):
        return any(a <= i < b for a, b in covered)

    # ONE DOCUMENT, ONE VOCABULARY. Running the prose-header path over a LaTeX paper
    # invents statements out of ordinary sentences: arXiv:2408.08514 contains a line
    # beginning with the word Theorem followed by a cross-reference, and it became a
    # second theorem node that does not exist in the paper. If the source is a LaTeX
    # document, its statements are its environments, full stop.
    if _LATEX_DOC_RE.search(raw):
        heads = []
    else:
        heads = [m for m in _MD_RE.finditer(raw) if not inside(m.start())]
    for i, m in enumerate(heads):
        kind = m.group("kind").lower()
        kind = {"hypothesis": "assumption"}.get(kind, kind)
        if kind not in KINDS:
            continue
        start = m.start()
        # the statement runs to the next header, the next LaTeX environment, or a blank line
        # followed by a non-indented line -- whichever comes first.
        end = heads[i + 1].start() if i + 1 < len(heads) else len(raw)
        for a, b in covered:
            if start < a < end:
                end = a
        chunk = raw[m.end():end]
        para = re.split(r"\n\s*\n", chunk, maxsplit=1)[0]
        real_end = m.end() + len(para)
        lab = _LABEL_RE.search(para)
        nodes.append(_node(kind, m.group("num"), (m.group("name") or None), para,
                           start, real_end, raw, lab.group(1) if lab else None))

    nodes.extend(extract_prose_definitions(raw, covered, emph_re))
    nodes.sort(key=lambda n: n["provenance"]["start"])
    for i, n in enumerate(nodes):
        n["id"] = "n%03d-%s%s" % (i, n["kind"], ("-" + n["number"]) if n["number"] else "")
    return nodes


def extract_edges(nodes: list[dict], raw: str) -> list[dict]:
    """Edges the SOURCE states. A label reference, or a textual 'by Lemma 3.2'."""
    by_label = {n["label"]: n["id"] for n in nodes if n.get("label")}
    by_number: dict[tuple[str, str], str] = {}
    for n in nodes:
        if n["number"]:
            by_number[(n["kind"], n["number"])] = n["id"]
            by_number[("*", n["number"])] = n["id"]

    edges = []
    for n in nodes:
        span = raw[n["provenance"]["start"]:n["provenance"]["end"]]
        for m in _REF_RE.finditer(span):
            for lab in m.group(1).split(","):
                tgt = by_label.get(lab.strip())
                if tgt and tgt != n["id"]:
                    edges.append({"from": n["id"], "to": tgt, "via": "label",
                                  "token": lab.strip()})
        for m in _TEXTREF_RE.finditer(span):
            kind, num = m.group(1).lower(), m.group(2)
            tgt = by_number.get((kind, num)) or by_number.get(("*", num))
            if tgt and tgt != n["id"]:
                edges.append({"from": n["id"], "to": tgt, "via": "prose",
                              "token": "%s %s" % (m.group(1), num)})

    # a proof immediately following a statement proves it, when the source does not say so
    order = sorted(nodes, key=lambda n: n["provenance"]["start"])
    for i, n in enumerate(order):
        if n["kind"] == "proof" and i > 0:
            prev = order[i - 1]
            if prev["kind"] in {"theorem", "lemma", "proposition", "corollary", "claim"}:
                edges.append({"from": n["id"], "to": prev["id"], "via": "adjacency",
                              "token": "proof follows statement"})

    seen, uniq = set(), []
    for e in edges:
        k = (e["from"], e["to"], e["via"], e["token"])
        if k not in seen:
            seen.add(k)
            uniq.append(e)
    return uniq


def build(raw: str, source_name: str = "<text>", *, preambles: list[str] | None = None) -> dict:
    env_map = discover_environments(raw, preambles)
    emph_re = _emph_regex(discover_emphasis_macros(raw, preambles))
    nodes = extract_nodes(raw, env_map, emph_re)
    edges = extract_edges(nodes, raw)
    kinds: dict[str, int] = {}
    for n in nodes:
        kinds[n["kind"]] = kinds.get(n["kind"], 0) + 1
    dangling = [m.group(1) for m in _REF_RE.finditer(raw)
                if m.group(1) not in {n.get("label") for n in nodes}]
    return {
        "schema": SCHEMA,
        "source": {"name": source_name, "sha256": _sha(raw.encode("utf-8")),
                   "bytes": len(raw.encode("utf-8"))},
        "nodes": nodes, "edges": edges,
        "environments": {k: v for k, v in sorted(env_map.items()) if k not in ENV_KIND},
        "summary": {"nodes": len(nodes), "edges": len(edges), "by_kind": kinds,
                    "targets": sum(kinds.get(k, 0) for k in
                                   ("theorem", "lemma", "proposition", "corollary", "claim")),
                    "unresolved_refs": sorted(set(dangling))},
    }


SELFTEST_TEX = r"""
\section{Preliminaries}

\begin{definition}[Bounded set]\label{def:bdd}
A set $S \subseteq \mathbb{R}$ is bounded if there is $M$ with $|s| \le M$ for all $s \in S$.
\end{definition}

\begin{notation}\label{not:sup}
We write $\sup S$ for the least upper bound of $S$.
\end{notation}

\begin{assumption}\label{ass:nonempty}
Throughout, $S$ is nonempty.
\end{assumption}

\begin{lemma}\label{lem:ub}
Every bounded nonempty $S$ has an upper bound.
\end{lemma}

\begin{proof}
Immediate from \ref{def:bdd} and \ref{ass:nonempty}.
\end{proof}

\begin{theorem}\label{thm:sup}
Every bounded nonempty $S$ has a supremum.
\end{theorem}

\begin{proof}
By \cref{lem:ub} the set of upper bounds is nonempty; apply \ref{not:sup}.
\end{proof}
"""

SELFTEST_MD = """
**Definition 1.** A graph is *cubic* if every vertex has degree three.

**Lemma 2.** Every cubic graph has an even number of vertices.

Proof. Sum the degrees; by Definition 1 the sum is 3n, which must be even.

**Theorem 3 (Main).** No cubic graph has seven vertices.

Proof. By Lemma 2 the count is even, and seven is odd.
"""


def selftest() -> int:
    bad = 0

    def case(label, got, want):
        nonlocal bad
        if got != want:
            bad += 1
            print("  FAIL %s: got %r, want %r" % (label, got, want))

    g = build(SELFTEST_TEX, "selftest.tex")
    k = g["summary"]["by_kind"]
    case("tex finds 1 definition", k.get("definition"), 1)
    case("tex finds 1 notation", k.get("notation"), 1)
    case("tex finds 1 assumption", k.get("assumption"), 1)
    case("tex finds 1 lemma", k.get("lemma"), 1)
    case("tex finds 1 theorem", k.get("theorem"), 1)
    case("tex finds 2 proofs", k.get("proof"), 2)
    case("no unresolved refs in the selftest", g["summary"]["unresolved_refs"], [])

    ids = {n["id"]: n for n in g["nodes"]}
    lem = next(n["id"] for n in g["nodes"] if n["kind"] == "lemma")
    thm = next(n["id"] for n in g["nodes"] if n["kind"] == "theorem")
    proofs = [n["id"] for n in g["nodes"] if n["kind"] == "proof"]
    E = {(e["from"], e["to"]) for e in g["edges"]}
    case("the second proof cites the lemma", (proofs[1], lem) in E, True)
    case("each proof attaches to its statement",
         (proofs[0], lem) in E and (proofs[1], thm) in E, True)

    # ⛔ PROVENANCE MUST BE EXACT, or a downstream semantic claim is unauditable.
    n = ids[lem]
    sl = SELFTEST_TEX[n["provenance"]["start"]:n["provenance"]["end"]]
    case("span hashes match the source bytes",
         hashlib.sha256(sl.encode()).hexdigest(), n["provenance"]["sha256"])
    case("span really contains the lemma text", "upper bound" in sl, True)

    m = build(SELFTEST_MD, "selftest.md")
    mk = m["summary"]["by_kind"]
    case("md finds the definition", mk.get("definition"), 1)
    case("md finds the lemma", mk.get("lemma"), 1)
    case("md finds the theorem", mk.get("theorem"), 1)
    case("md finds both proofs", mk.get("proof"), 2)
    ME = {(e["from"], e["to"], e["via"]) for e in m["edges"]}
    case("prose 'by Lemma 2' becomes an edge",
         any(v == "prose" for _, _, v in ME), True)
    # a definition is NOT a target: the fixture has Definition 1, Lemma 2, Theorem 3, so
    # the formalization targets are the lemma and the theorem. The first expectation here
    # said 3 and was simply wrong about what `targets` counts.
    case("md counts 2 targets (the definition is not one)", m["summary"]["targets"], 2)

    # ⛔ AN UNRESOLVED REFERENCE IS REPORTED, NEVER DROPPED. A silently ignored \\ref is a
    # dependency the blueprint will never know it is missing.
    g2 = build(SELFTEST_TEX + "\n\\begin{lemma}\nSee \\ref{def:nowhere}.\n\\end{lemma}\n")
    case("a dangling ref is surfaced", g2["summary"]["unresolved_refs"], ["def:nowhere"])

    total = 17
    print("source_graph selftest: %d/%d" % (total - bad, total))
    return 1 if bad else 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--in", dest="inp")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    if a.selftest:
        return selftest()
    if not a.inp:
        ap.error("need --in <file> or --selftest")
    p = Path(a.inp)
    raw = p.read_text(encoding="utf-8", errors="replace")
    # a paper's theorem vocabulary often lives in a sibling style file it \\input s
    pre = [q.read_text(encoding="utf-8", errors="replace")
           for q in sorted(p.parent.glob("*.tex")) if q != p]
    g = build(raw, p.name, preambles=pre)
    print(json.dumps(g["summary"], indent=2))
    if a.out:
        Path(a.out).write_text(json.dumps(g, indent=2) + "\n", encoding="utf-8")
        print("graph -> " + a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
