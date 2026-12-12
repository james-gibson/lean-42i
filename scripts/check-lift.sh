#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Lift FortyTwoI.CheckLift
lake env lean FortyTwoI/CheckLift.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-lift: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-lift: positive nominal lift, negative dual lift, and the Re=1/2 preimage; no ζ/RH claim"
