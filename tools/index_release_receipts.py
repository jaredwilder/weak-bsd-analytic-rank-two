#!/usr/bin/env python3
"""Regenerate the direct module-log axiom register from the checked-in archive.
Run from any directory: python3 tools/index_release_receipts.py
No external packages or network access required. The index is evidence of archived
prints, not a new Lean build. Names are deduplicated only for reporting.
"""
import csv, json, re, subprocess
from collections import defaultdict
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
AX = {"propext", "Classical.choice", "Quot.sound"}
PAT = re.compile(r"^'([^'\n]+)' (?:depends on axioms: \[([\s\S]*?)\]|does not depend on any axioms)", re.M)
FIELDS = ["release","declaration","printed_axioms","axiom_status","log_error_flag","source_candidate","log_path","log_git_blob"]
def paths():
    for d in sorted((ROOT / "evidence").glob("bsd-*")):
        if not d.is_dir(): continue
        if d.name == "bsd-e34-central-strike-20261203":
            for log in sorted((d/"receipts/replay").glob("*.log")): yield d.name, d/(log.stem+".lean"), log
        elif d.name == "bsd-e34-full-close-20261203":
            names = {"fullclose":"E34FullClose","final_shared_replay":"E34FullClose","moment":"E34Moment"}
            lookup = {p.stem.lower():p for p in d.glob("*.lean")}
            for log in sorted((d/"receipts").glob("*.log")):
                k=log.stem; src=lookup.get(("tableshard"+k[-2:]) if re.fullmatch(r"shard\d\d",k) else names.get(k,k).lower())
                if src is None: raise ValueError(f"No source candidate for {log}")
                yield d.name,src,log
        elif d.name=="bsd-native-cusp-strike-20261204":
            names={"analytic":"NativeAnalytic","cusp":"NativeCusp","generators":"NativeGenerators","growth":"NativeGrowth"}
            for k,v in names.items():yield d.name,d/(v+".lean"),d/(k+".replay.log")
        else:
            for src in sorted(d.glob("*.lean")):
                log=src.with_suffix(".log")
                if log.exists():yield d.name,src,log
    for d,g in [(ROOT/"solve/strongbsd/tower","strongbsd-tower"),(ROOT/"solve/strongbsd/sha","strongbsd-sha")]:
        for src in sorted(d.glob("*.lean")):
            log=src.with_suffix(".log")
            if log.exists():yield g,src,log
def main():
    rows=[]; seen=set()
    for release,source,log in paths():
        if log in seen:continue
        seen.add(log)
        if not source.is_file() or not log.is_file():raise FileNotFoundError((source,log))
        txt=log.read_text(encoding="utf-8")
        err=bool(re.search(r": error:|^error:",txt,re.M))
        blob=subprocess.check_output(["git","hash-object",str(log)],cwd=ROOT,text=True).strip()
        for m in PAT.finditer(txt):
            name,ax=m.groups(); ax=" ".join((ax or "").split())
            standard=all(not v.strip() or v.strip() in AX for v in ax.split(","))
            rows.append([release,name,ax,"standard" if standard else "nonstandard","error" if err else "none",source.relative_to(ROOT).as_posix(),log.relative_to(ROOT).as_posix(),blob])
    rows.sort(key=lambda r:(r[0],r[1],r[6]))
    out=ROOT/"docs/receipt-index/RELEASE_RECEIPTS.tsv"
    with out.open("w",encoding="utf-8",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n");writer.writerow(FIELDS);writer.writerows(rows)
    groups=defaultdict(set)
    for r in rows:groups[r[0]].add(r[1])
    print(json.dumps({"logs_read":len(seen),"rows":len(rows),"distinct_names":len({r[1] for r in rows}),"group_names":{k:len(v) for k,v in groups.items()}},indent=2))
if __name__=="__main__":main()
