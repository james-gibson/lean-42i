#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.CarrierBridge FortyTwoI.Plane
lake env lean FortyTwoI/CheckCarrier.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-carrier: blocked output; checked conditional output must not contain sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-carrier: verified conditional FoldedCarrier checks; no RH target required"
