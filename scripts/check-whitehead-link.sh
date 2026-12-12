#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.WhiteheadLink FortyTwoI.CheckWhiteheadLink
lake env lean FortyTwoI/CheckWhiteheadLink.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-whitehead-link: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-whitehead-link: signed-zero link (odd parity) vs unlink (even parity); no ζ/RH claim"
