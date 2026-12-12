#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.NegativeZero FortyTwoI.CheckNegativeZero
lake env lean FortyTwoI/CheckNegativeZero.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-negative-zero: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-negative-zero: verified oriented zero keeps its 42i status; numerical -0 and status are separate; no ζ/RH bridge"
