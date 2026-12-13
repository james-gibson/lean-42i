#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ModifiedGRH FortyTwoI.CheckModifiedGRH
lake env lean FortyTwoI/CheckModifiedGRH.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-modified-grh: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-modified-grh: mGRH notated — critical/real line are fold-invariant, meet at 0_42 = 1/2"
