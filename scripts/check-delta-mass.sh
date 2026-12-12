#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.DeltaMass FortyTwoI.CheckDeltaMass
lake env lean FortyTwoI/CheckDeltaMass.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-delta-mass: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-delta-mass: singular delta carrier at the nominal origin; signed-zero off point; no ζ/RH claim"
