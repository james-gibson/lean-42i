#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.ModifiedGRH FortyTwoI.TrivialSeeds FortyTwoI.CheckTrivialSeeds
lake env lean FortyTwoI/CheckTrivialSeeds.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-trivial-seeds: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-trivial-seeds: trivial seeds on the real line; no nontrivial zero with Re <= 0"
