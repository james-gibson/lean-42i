#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ZeroSplitPosture FortyTwoI.CheckZeroSplitPosture
lake env lean FortyTwoI/CheckZeroSplitPosture.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-zero-split-posture: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-zero-split-posture: verified posZero/negZero split with complement, neg, rotate, and real half-turn parities; no upstream proof used"
