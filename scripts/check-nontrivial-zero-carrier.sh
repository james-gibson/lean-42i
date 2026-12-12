#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.NontrivialZeroCarrier FortyTwoI.CheckNontrivialZeroCarrier
lake env lean FortyTwoI/CheckNontrivialZeroCarrier.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-nontrivial-zero-carrier: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-nontrivial-zero-carrier: critical-line carrier notation; trivial zeros do not invert with nontrivial; RH not claimed"
