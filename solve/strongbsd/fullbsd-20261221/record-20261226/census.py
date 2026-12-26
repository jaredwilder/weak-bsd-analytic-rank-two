"""census.py - /doubt vault-full-strength: every strong-BSD win row in the VVC ledger (all sessions) vs the vault's
main tree and README. Per row: VAULTED (a .lean/.log file it names is in the vault tree), TOLD (a theorem or file it
names appears in the README), by session. Writes census.json + census.txt."""
import json, os, re, sys, collections
SP = sys.argv[1]
LED = "C:/Users/jared/.claude/projects/C--Users-jared-Local-Sites-woocommerce-enterprise/vvc-ledger/ledger.jsonl"
tree = [l.strip() for l in open(os.path.join(SP, "vault_tree.txt"), encoding="utf-8")]
base = collections.defaultdict(list)
for t in tree:
    base[os.path.basename(t)].append(t)
stems = {os.path.splitext(os.path.basename(t))[0] for t in tree}
readme = open(os.path.join(SP, "vault_readme.md"), encoding="utf-8").read()
TOPIC = re.compile(r"strongbsd|strong-bsd|fullbsd|full-bsd|strong_bsd", re.I)
WIN = re.compile(r"^\s*(WON|RESULT|CLOSED|CLOSE|REDUCED|FIELD-MOVING|WORLD-CHANGING)|kernel CLEAN|CLEAN std|std axioms", re.I)
latest = {}
for line in open(LED, encoding="utf-8"):
    try:
        r = json.loads(line)
    except Exception:
        continue
    k = r.get("key") or ""
    if TOPIC.search(k):
        latest[k] = r
rows = []
for k, r in latest.items():
    v = r.get("value") or ""
    if not WIN.search(v):
        continue
    s = str(r.get("session") or r.get("sid") or "")[:8]
    files = set(re.findall(r"([A-Za-z0-9_\-]+\.(?:lean|log))", v))
    fstems = {os.path.splitext(f)[0] for f in files}
    heads = set(re.findall(r"\b([A-Z]{1,6}\d{1,4}[a-z0-9]{0,4})(?:_fullBSD_Q)?\b", v))
    thms = set(re.findall(r"`([A-Za-z_][A-Za-z0-9_'.]{3,})`", v)) | set(re.findall(r"\b([a-z][a-z0-9]*(?:_[a-z0-9]+){2,})\b", v))
    vaulted = any(f in base for f in files) or any(st in stems for st in fstems) or any((h + "_fullBSD_Q") in stems for h in heads)
    told = any(t in readme for t in thms if len(t) > 6) or any(f in readme for f in files) or any(re.search(r"\b%s\b" % re.escape(h), readme) for h in heads if len(h) >= 3)
    rows.append({"key": k, "session": s, "ts": (r.get("ts") or "")[:10], "vaulted": vaulted, "told": told,
                 "files": sorted(files)[:6], "value": v[:200]})
by = collections.defaultdict(collections.Counter)
for x in rows:
    c = by[x["session"]]
    c["rows"] += 1; c["vaulted"] += x["vaulted"]; c["told"] += x["told"]; c["neither"] += (not x["vaulted"] and not x["told"])
tot = collections.Counter()
for c in by.values():
    tot.update(c)
json.dump(rows, open("census.json", "w", encoding="utf-8"), ensure_ascii=False, indent=0)
with open("census.txt", "w", encoding="utf-8") as f:
    f.write("vault main tree %d files, README %d chars\n" % (len(tree), len(readme)))
    f.write("TOTAL win rows %(rows)d | vaulted %(vaulted)d | told %(told)d | neither %(neither)d\n" % tot)
    for s, c in sorted(by.items(), key=lambda kv: -kv[1]["rows"]):
        f.write("  %-8s rows %4d vaulted %4d told %4d neither %4d\n" % (s, c["rows"], c["vaulted"], c["told"], c["neither"]))
print(open("census.txt", encoding="utf-8").read())
