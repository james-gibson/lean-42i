#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ThurstonGeometries FortyTwoI.CheckThurstonGeometries
lake env lean FortyTwoI/CheckThurstonGeometries.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-thurston-geometries: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-thurston-geometries: 4 status slots x 2 parity slots = 8 geometry slots (notation only); no ζ/RH claim"
