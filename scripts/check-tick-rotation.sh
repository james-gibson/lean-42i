#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.TickRotation FortyTwoI.CheckTickRotation
lake env lean FortyTwoI/CheckTickRotation.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-tick-rotation: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-tick-rotation: verified rotation cycle, line invariance, and complement; claim-plane only; no ζ/RH bridge"
