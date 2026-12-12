#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ZeroWobbleCounterexample FortyTwoI.CheckZeroWobbleCounterexample
lake env lean FortyTwoI/CheckZeroWobbleCounterexample.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-zero-wobble-counterexample: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-zero-wobble-counterexample: verified a valid GroundedCarrier where universal zero-wobble exclusion is false"
