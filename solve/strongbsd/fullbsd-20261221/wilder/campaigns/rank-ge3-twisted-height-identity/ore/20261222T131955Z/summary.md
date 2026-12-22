# ORE MINE -- 20261222T131955Z

miner: `oracle/tools/msl_ore_miner.py` v1.0.0 | source: 1 campaigns

**PROPOSE ONLY.** Nothing here has been ingested. The ingestion commands are
in `ore-miner-integration.md`; each is an operator action.

## Verdicts

| verdict | n | meaning |
|---|---|---|
| VERIFIED | 0 | re-derived from the defining property / recomputed exactly |
| FALSE | 0 | a counterexample was computed; the row carries it |
| HAND_AUDIT | 45 | real content, no exact check exists here -- a human's hour |
| NONRESULT | 0 | the row itself states it has nothing to verify |
| SLUDGE | 0 | harness exhaust: verifier meta-prose with no mathematical content |
| **total** | **45** | |

## Emitted files

| file | rows | ingestion |
|---|---|---|
| `gold.jsonl` | 2 | read; promote by hand |
| `kills.jsonl` | 0 | `RouteRegistry.kill(route, 'K8', note=reason)` |
| `witnesses.jsonl` | 0 | `msl_witness_bank.py --bank-from-jsonl` |
| `demand.jsonl` | 0 | formalizer priority / next-round packet |
| `rows.jsonl` | 45 | every typed row, verdict included |

## Kinds

- `witness`: 8
- `identity`: 25
- `classification`: 1
- `universal`: 11
- `nonresult`: 0

## Campaign coverage

1 distinct campaigns / scopes.

- `wilder-wilder-bsd-rank-ge3-twisted-height-identity`: 45 rows
