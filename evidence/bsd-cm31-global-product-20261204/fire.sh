#!/usr/bin/env bash
set -eo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source /root/work/shared/weakbsd-solve-gpt/GPT6_H1_GZK_UNRESTRICTED_DIRECT_20261202_1857/ENV.sh
export LEAN_PATH="$REL:/root/work/shared/weakbsd-solve-gpt/BSD_CM31_ALL_GOOD_PRIMES_20261204:/root/work/shared/weakbsd-solve-gpt/BSD_CM31_NATIVE_EULER_20261204:/root/claude-solve/hasse:/root/claude-solve/bridgefam/olean:$LEAN_PATH:/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_CLEAN_ALL_KOLYVAGIN_CM31_20261202_1804:/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_ALL_INERT_CM31_RESIDUES_20261202_1741:/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_CM31_INERT11_INTEGRAL_RING_FIELD_20261202_1730:/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711:/root/work/shared/weakbsd-solve-gpt/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641:/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905:/root/work/shared/weakbsd-solve-gpt/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622"
export LEAN_PATH="$LEAN_PATH:/root/claude-solve/rankfam:/root/claude-solve/link41/olean:/root/claude-solve/fareylink/olean:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:/root/arena/solve/b41/olean:/root/arena/solve/c41/olean"
lake env lean --root="$REL" "$@"
