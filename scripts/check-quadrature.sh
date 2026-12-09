#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Quadrature FortyTwoI.CheckQuadrature
lake env lean FortyTwoI/CheckQuadrature.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-quadrature: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-quadrature: verified conditional checks; h_closure remains explicit; no rendered/RH/verified-target claim"
