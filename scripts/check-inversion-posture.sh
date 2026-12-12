#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.InversionPosture FortyTwoI.CheckInversionPosture
lake env lean FortyTwoI/CheckInversionPosture.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-inversion-posture: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-inversion-posture: three inversions decry, four match; no upstream proof used; no ζ/RH bridge"
