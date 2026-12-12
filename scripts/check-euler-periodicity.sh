#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.EulerPeriodicity FortyTwoI.CheckEulerPeriodicity
lake env lean FortyTwoI/CheckEulerPeriodicity.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-euler-periodicity: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-euler-periodicity: Euler identity e^(iπ)+1=0, the 1/2-step inversion, and u(x,t)=u(x+e_j,t); no ζ/RH claim"
