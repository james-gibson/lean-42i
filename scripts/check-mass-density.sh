#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.MassDensity FortyTwoI.CheckMassDensity
lake env lean FortyTwoI/CheckMassDensity.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-mass-density: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-mass-density: finitary density functor, part->whole additivity, and signed-zero notation; no ζ/RH claim"
