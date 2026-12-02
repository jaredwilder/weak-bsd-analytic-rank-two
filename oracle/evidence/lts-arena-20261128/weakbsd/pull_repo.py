"""Pull every weakBSD reduction and step proof from lefttosolve2/open-math-agents main into ./repo/.
Run: python pull_repo.py   (needs gh; read-only on GitHub)
"""
import base64
import json
import pathlib
import subprocess

REPO = "lefttosolve2/open-math-agents"
OUT = pathlib.Path(__file__).parent / "repo"


def gh(path):
    r = subprocess.run(["gh", "api", f"repos/{REPO}/{path}"], capture_output=True, text=True, encoding="utf-8")
    return json.loads(r.stdout) if r.returncode == 0 else None


tree = gh("git/trees/main?recursive=1")
paths = [t["path"] for t in (tree or {}).get("tree", []) if "weakBSD" in t["path"] and t["path"].endswith(".lean")]
print(f"truncated={tree.get('truncated') if tree else None} weakBSD files={len(paths)}")
OUT.mkdir(exist_ok=True)
for p in paths:
    blob = gh(f"contents/{p}")
    if blob and "content" in blob:
        txt = base64.b64decode(blob["content"]).decode("utf-8")
        (OUT / p.replace("/", "__")).write_text(txt, encoding="utf-8")
        print(f"{len(txt):>7}  {p}")
