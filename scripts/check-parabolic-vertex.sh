#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ParabolicVertex FortyTwoI.CheckParabolicVertex
lake env lean FortyTwoI/CheckParabolicVertex.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-parabolic-vertex: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-parabolic-vertex: verified conditional parabolic-vertex checks; h_bridge remains explicit; no rendered/RH/verified-target claim"
