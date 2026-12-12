#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.SubRiemannian FortyTwoI.CheckSubRiemannian
lake env lean FortyTwoI/CheckSubRiemannian.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-subriemannian: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-subriemannian: dimension-agnostic grade, prismatic-inverse ± tangent test, 2^d bitmask, bracket fold; no connectivity/Hodge claim"
