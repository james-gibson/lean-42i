#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.HodgeCycle FortyTwoI.CheckHodgeCycle
lake env lean FortyTwoI/CheckHodgeCycle.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-hodge-cycle: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-hodge-cycle: triangle-cluster cycle closure and ± orientation parity; Hodge conjecture not claimed"
