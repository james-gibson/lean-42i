#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.StatusGroup FortyTwoI.CheckStatusGroup
lake env lean FortyTwoI/CheckStatusGroup.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-status-group: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-status-group: verified claim-plane status multiplication is a commutative group; no ζ/RH bridge"
