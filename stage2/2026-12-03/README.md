# Estate master ledger — entry point

> **Latest audited continuation (Pass 6):** [CURRENT_MISSION_STATE.md](CURRENT_MISSION_STATE.md) links the three fresh E137/E257/E313 terminal Lean replays, precise source hashes, new Claude final-source versions, complete compiler receipts, and open verification/novelty gates. Read it alongside the original Pass 5 synthesis.\n\n
This directory is the **persistent source-backed research memory** for the weak-BSD estate. It is not a new unconditional proof of universal BSD.

**Start here:**
1. [MASTER_ESTATE_SYNTHESIS.md](MASTER_ESTATE_SYNTHESIS.md) — the quantitative audit and integrated mathematical picture.
2. [MASTER_RESEARCH_GRAPH.json](MASTER_RESEARCH_GRAPH.json) — 32 conceptual mathematics nodes and 35 explicitly typed edges. Edges **do not** assert native Lean `import` relations.
3. [CAMPAIGN_MASTER_LEDGER.tsv](CAMPAIGN_MASTER_LEDGER.tsv) — all 914 originally indexed research work groups, with mechanical source and historical-receipt counts.
4. [SOURCE_OCCURRENCES_MASTER_LEDGER.tsv.gz](SOURCE_OCCURRENCES_MASTER_LEDGER.tsv.gz) — all 11,862 originally indexed Lean source occurrences; original SHA256, freshly computed Git blob identity, campaign, lexical topic hints and uncertain verification scope.
5. [ARENA_SOLVE_ADDITIONAL_LEAN.tsv.gz](ARENA_SOLVE_ADDITIONAL_LEAN.tsv.gz) — **723** source files previously excluded from Stage1; **691** new distinct Lean hashes. [ARENA_SOLVE_EXTENSION_SUMMARY.json](ARENA_SOLVE_EXTENSION_SUMMARY.json) has exact counts.
6. [GITHUB_UNMATCHED_LEAN_PATHS.tsv](GITHUB_UNMATCHED_LEAN_PATHS.tsv) — **369** tracked GitHub Lean paths without byte-identical local indexed source. These files are **in the repo**, not missing.
7. [SOURCE_VERSION_DIVERGENCES.tsv](SOURCE_VERSION_DIVERGENCES.tsv) — historical repository/local divergence for five Claude bridge proofs and their duplicated `olean/` source paths. Both versions preserved.
8. [RECEIPT_HIGH_SIGNAL_LEDGER.tsv.gz](RECEIPT_HIGH_SIGNAL_LEDGER.tsv.gz) — 2,613 historic theorem-axiom log entries with significant mathematical names, not 2,613 accepted final theorems.
9. [CROSS_CAMPAIGN_EXACT_HASHES.tsv](CROSS_CAMPAIGN_EXACT_HASHES.tsv) — matching Lean source bytes reused in different campaigns; **no author attribution is inferred**.
10. [MASTER_LEDGER_MANIFEST.json](MASTER_LEDGER_MANIFEST.json) and [GITHUB_SNAPSHOT.json](GITHUB_SNAPSHOT.json) — byte SHA256s, raw vs compressed sizes, exact pinned main GitHub commit.

**Scripts:** `estate_master_ledger.py` (Stage1 source and historical receipts), `scan_arena_solve_extension.py` (bounded missing-root scan), and `reconcile_repository_sources.py` (Git object SHA1 provenance). All are read-only and use Python's standard library.

**Binary compressed TSV is intentional.** `python3 -c 'import gzip; print(gzip.open("SOURCE_OCCURRENCES_MASTER_LEDGER.tsv.gz","rt").readline())'` opens a real gzip blob in a normal git checkout. Pass4's previously generated [21-claim scholarly register](../2026-12-02/PASS4_RESEARCH_CLAIMS.csv) and [184-endpoint theorem log ledger](../2026-12-02/PASS4_ENDPOINT_LEDGER.csv) remain the higher-trust *curated* claim layers.

**Be rigorous:** file inventory ≠ lemma ≠ accepted Lean theorem ≠ new mathematics ≠ first publication. `Rat.weakBSD` is still open.

**Crediting:** the repo's original README identifies Claude Opus's role in rank-two closes and contributions from GPT-6 workspaces. This ledger retains both; copied bytes between agent folders are not proof of who first authored them.

**One-command rerun and integrity audit:** from a checked-out copy of the repo with the original Stage1 index and GPT-BOX source tree accessible, run:

```bash
python3 stage2/2026-12-03/replay_pass5.py \\
  --stage1 /root/work/gpt6-bsd-full-index-stage1/INDEX_STAGE1 \\
  --arena /root/arena/solve \\
  --out /tmp/estate-pass5-replayed
```

This reconstructs the frozen GitHub tree TSV from the shipped gzip, reruns the three read-only indexing/reconciliation scripts, and compares all reconstructed raw/gzip SHA-256 values with `MASTER_LEDGER_MANIFEST.json`. A successful run demonstrates repeatable **inventory identities and evidence indexing**, not accepted formal proofs or mathematical novelty.

**Future sessions:** start with [RESUME_PROTOCOL.md](RESUME_PROTOCOL.md), use the [12-task evidence-gated work queue](NEXT_PASS_QUEUE.tsv), and inspect the completed [reproducibility receipt](PASS5_REPLAY_RECEIPT.md). The entire procedure is designed to work without remembering this chat.
