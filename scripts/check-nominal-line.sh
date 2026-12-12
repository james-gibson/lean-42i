#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.NominalLine FortyTwoI.CheckNominalLine
lake env lean FortyTwoI/CheckNominalLine.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-nominal-line: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-nominal-line: verified affine nominal line, signed rays, tick rotation, and RH-equivalence; membership remains open"
