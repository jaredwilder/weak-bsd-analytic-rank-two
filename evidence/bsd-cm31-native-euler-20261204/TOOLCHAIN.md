# Replay environment

The launcher sources the existing shared GZK environment and includes the
specific peer build directories in LEAN_PATH. SOURCE_SHA256SUMS covers
all seven source modules and both launchers. PEER_SHA256SUMS records the
original CountJoin source and selected critical compiled dependencies.
The replay does not recursively rebuild every imported module.

FormalConjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`

Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`

Lean: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
