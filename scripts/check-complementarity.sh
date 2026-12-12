#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Complementarity FortyTwoI.CheckComplementarity
lake env lean FortyTwoI/CheckComplementarity.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-complementarity: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-complementarity: verified null-complementarity invariants; no analytic bridge discharged; no RH/verified-target claim"
