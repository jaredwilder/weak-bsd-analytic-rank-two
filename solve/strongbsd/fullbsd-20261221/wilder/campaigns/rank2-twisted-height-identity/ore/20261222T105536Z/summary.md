# ORE MINE -- 20261222T105536Z

miner: `oracle/tools/msl_ore_miner.py` v1.0.0 | source: 1 campaigns

**PROPOSE ONLY.** Nothing here has been ingested. The ingestion commands are
in `ore-miner-integration.md`; each is an operator action.

## Verdicts

| verdict | n | meaning |
|---|---|---|
| VERIFIED | 1 | re-derived from the defining property / recomputed exactly |
| FALSE | 0 | a counterexample was computed; the row carries it |
| HAND_AUDIT | 13 | real content, no exact check exists here -- a human's hour |
| NONRESULT | 0 | the row itself states it has nothing to verify |
| SLUDGE | 1 | harness exhaust: verifier meta-prose with no mathematical content |
| **total** | **15** | |

## Emitted files

| file | rows | ingestion |
|---|---|---|
| `gold.jsonl` | 1 | read; promote by hand |
| `kills.jsonl` | 0 | `RouteRegistry.kill(route, 'K8', note=reason)` |
| `witnesses.jsonl` | 0 | `msl_witness_bank.py --bank-from-jsonl` |
| `demand.jsonl` | 0 | formalizer priority / next-round packet |
| `rows.jsonl` | 15 | every typed row, verdict included |

## Kinds

- `witness`: 3
- `identity`: 8
- `classification`: 0
- `universal`: 4
- `nonresult`: 0

## Top verified

- **wilder-wilder-bsd-rank2-twisted-height-identity** `wilder-wilder-bsd-rank2-twisted-height-identity:transcript.jsonl:8`
  - MSL_DIALECT v2.2 MSL_PROFILE MSL-F NODE ROUTE hypothesis-free arithmetic data of E34 : 2-torsion and discriminant LEAN_RESULT wilder-bsd-r2-E34-2torsion-disc KERNEL_CHECKED hypotheses=[] ; (0,0),(34,0
  - 1 closed claim(s) recomputed exactly: 16/16*1 = 1 ; 1 = 1

## Campaign coverage

1 distinct campaigns / scopes.

- `wilder-wilder-bsd-rank2-twisted-height-identity`: 15 rows
