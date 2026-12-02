#!/usr/bin/env bash
f="$1"
timeout 35 lean --root="$D" "$f" > "${f%.lean}.log" 2>&1
rc=$?
printf '%s\n' "$rc" > "${f%.lean}.exit"
printf '%s exit=%s\n' "$(basename "$f")" "$rc"
