#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.LimitSelection FortyTwoI.CheckLimitSelection
lake env lean FortyTwoI/CheckLimitSelection.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-limit-selection: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-limit-selection: verified limit ratio 1/2 vs additive midpoint 3/2; no ζ/BSD bridge; no RH/verified-target claim"
