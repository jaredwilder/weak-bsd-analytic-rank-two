# ORE MINE -- 20261222T115659Z

miner: `oracle/tools/msl_ore_miner.py` v1.0.0 | source: 1 campaigns

**PROPOSE ONLY.** Nothing here has been ingested. The ingestion commands are
in `ore-miner-integration.md`; each is an operator action.

## Verdicts

| verdict | n | meaning |
|---|---|---|
| VERIFIED | 0 | re-derived from the defining property / recomputed exactly |
| FALSE | 0 | a counterexample was computed; the row carries it |
| HAND_AUDIT | 26 | real content, no exact check exists here -- a human's hour |
| NONRESULT | 0 | the row itself states it has nothing to verify |
| SLUDGE | 0 | harness exhaust: verifier meta-prose with no mathematical content |
| **total** | **26** | |

## Emitted files

| file | rows | ingestion |
|---|---|---|
| `gold.jsonl` | 1 | read; promote by hand |
| `kills.jsonl` | 0 | `RouteRegistry.kill(route, 'K8', note=reason)` |
| `witnesses.jsonl` | 0 | `msl_witness_bank.py --bank-from-jsonl` |
| `demand.jsonl` | 0 | formalizer priority / next-round packet |
| `rows.jsonl` | 26 | every typed row, verdict included |

## Kinds

- `witness`: 6
- `identity`: 15
- `classification`: 1
- `universal`: 4
- `nonresult`: 0

## Campaign coverage

1 distinct campaigns / scopes.

- `wilder-wilder-bsd-rank-ge3-twisted-height-identity`: 26 rows
