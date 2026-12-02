# Stage 1: read-only recovery, complete source indexing

Two independent scans matched all **39,846** scoped files (11,862 Lean; 20,352 SHA-256-hashed research source files), with no additions, deletions, or modifications. Original source and receipt text is preserved in four SHA-sealed tar.gz archives represented here as exact binary parts. The original source files have not been edited.

## Reassemble archives

For each tar.gz with .part-000, .part-001 etc, concatenate the parts in increasing numeric order into the base tar.gz filename:

```bash
cat stage1/2026-12-02/snapshots/GPT_SHARED_SOURCE_AND_RECEIPTS_20261202.tar.gz.part-* > /tmp/GPT_SHARED_SOURCE_AND_RECEIPTS_20261202.tar.gz
sha256sum /tmp/GPT_SHARED_SOURCE_AND_RECEIPTS_20261202.tar.gz
# Compare against the archive SHA256 in transfer-manifest.json / index/ARCHIVE_SNAPSHOT_SUMMARY.json
tar -tzf /tmp/GPT_SHARED_SOURCE_AND_RECEIPTS_20261202.tar.gz | head
```

A small unsplit archive is directly named *.tar.gz. For compressed indexes, concatenate the .gz.part-* fragments first and then run gzip -dc. Inspect transfer-manifest.json before reassembly and verify SHA256s.

## Scope and status

Index details: [README_INDEX.md](index/README_INDEX.md). The repo's preexisting Claude E41/E137 work is preserved unmodified. Historic Lean axiom logs are indexed but not substituted for independent kernel verification. The unrestricted BSD theorem is **not** claimed solved by this indexing commit. The three reportedly missing items remain an unresolved name-matching task; see index/MISSING_THREE_RECONCILIATION.md.

Session cross-check: three preserved BSD transcripts, SHA-256 verified twice, 142 fenced blocks including 38 verbatim Lean snippets; the full session transcripts are in the user's separate emergency recovery artifact rather than included in these server-source archives.
