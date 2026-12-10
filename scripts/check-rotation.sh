#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Rotation FortyTwoI.CheckRotation
lake env lean FortyTwoI/CheckRotation.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-rotation: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-rotation: verified 42i claim-plane registers and ladder; realityRelation remains separate; no ζ/RH bridge"
