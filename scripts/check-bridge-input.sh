#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.BridgeInput FortyTwoI.CheckBridgeInput
lake env lean FortyTwoI/CheckBridgeInput.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-bridge-input: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-bridge-input: conditional 42i-through-itself composition; h_bridge supplied, not proved; no upstream proof used"
