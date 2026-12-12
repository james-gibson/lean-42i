#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.TruthStatus FortyTwoI.CheckTruthStatus
lake env lean FortyTwoI/CheckTruthStatus.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-truth-status: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-truth-status: verified 42i verified/presumed status multiplication; arithmetic and status stay separate; no ζ/RH bridge"
