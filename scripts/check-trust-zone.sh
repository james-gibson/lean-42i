#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.TrustZone FortyTwoI.CheckTrustZone
lake env lean FortyTwoI/CheckTrustZone.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-trust-zone: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-trust-zone: verified conditional TrustZone checks; no rendered/RH/verified-target claim"
