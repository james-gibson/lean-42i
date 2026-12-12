#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Reduction FortyTwoI.CheckReduction
lake env lean FortyTwoI/CheckReduction.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-reduction: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-reduction: H_bridge <-> RhStatement; the reduction is complete, the proof of the hinge is open"
