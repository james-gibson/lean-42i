#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.FoldThrough FortyTwoI.CheckFoldThrough
lake env lean FortyTwoI/CheckFoldThrough.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-fold-through: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-fold-through: 1-s preserves wobble; -s and a single 90-degree tick do not; four ticks return"
