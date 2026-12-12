#!/usr/bin/env python3
"""Extract the original five December 12 EDS/Weierstrass port modules by SHA-256.

No imports or source formatting are rewritten. The archive is a historical
session artifact; the upstream authorship and source headers are retained.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ARCHIVE_SHA256 = "026323be80d604d996935d038ac9b2a3fcc7836ee48bc8ffc73eef87cea8603d"
PREFIX = "solve/strongbsd/session-2026-12-12/evidence/receipts/oracle/evidence/solve-fullbsd-20261210/"
MODULES = {
    "EDSPR.lean": "7e86a1eb5023c5f6445d1acda5a77c1f47da3a146daf8936c7096b71e940715c",
    "ZS1.lean": "0c178ec0d3390d818005b9f52e31ec5b3ff559b61f1008a0f1b76bce123b6987",
    "ZS2.lean": "ac6c935db15883ea32fa588a0c3d5d64c7fd58896228fff0733513ab16db25a1",
    "ZSP.lean": "8ef29729251d6165fb201bdb8d4db03ec20923c27e96837172c94013c2116fdb",
    "ZSMUL.lean": "f5c2b1f5171c8dbb826888aefd0fa9fe48f19ada6938f55488793832f9c1ed3c",
}
RECEIPTS = (
    "edspr.log", "edspr.out", "edspr2.out",
    "zs1.log", "zs1.out", "zs2.out",
    "zsp.out", "zsmul.log", "zsmul.out",
)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, default=Path("solve/strongbsd/elliptic-multiplication"))
    args = parser.parse_args()
    if not args.archive.is_file():
        parser.error(f"Source ZIP not found: {args.archive}")
    if args.out.exists():
        parser.error(f"Destination already exists; refusing to overwrite: {args.out}")
    if digest(args.archive.read_bytes()) != ARCHIVE_SHA256:
        parser.error("Source ZIP SHA-256 mismatch; refusing to import unknown bytes")
    verified = {}
    with zipfile.ZipFile(args.archive) as source:
        for name, expected in MODULES.items():
            raw = source.read(PREFIX + name)
            if digest(raw) != expected:
                parser.error(f"SHA-256 mismatch: {name}")
            verified[name] = raw
        for name in RECEIPTS:
            verified["receipts/" + name] = source.read(PREFIX + name)
        verified["archive_alternates/EDSPR.clean0.lean"] = source.read(PREFIX + "EDSPR.clean0.lean")

    # All checks pass before anything is written.
    args.out.mkdir(parents=True, exist_ok=False)
    hashes = {}
    for rel, data in verified.items():
        dest = args.out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        hashes[rel] = digest(data)
    manifest = {
        "source_archive": args.archive.name,
        "source_zip_sha256": ARCHIVE_SHA256,
        "preserved_original_bytes": True,
        "source_attribution": "EDSPR (PR13782, David Kurniadi Angdinata, Apache-2.0); ZS1/ZS2/ZSMUL (PR41197 port)",
        "sha256": hashes,
        "verification": "source SHA-256 checked; original compilation logs preserved; no fresh Lean build",
    }
    (args.out / "SOURCE_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Extracted {len(MODULES)} source modules and {len(RECEIPTS)} receipts into {args.out}")
    print("Source bytes verified; archived compiler receipts preserved")

if __name__ == "__main__":
    main()
