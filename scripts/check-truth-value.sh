#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.TruthValue FortyTwoI.CheckTruthValue
lake env lean FortyTwoI/CheckTruthValue.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-truth-value: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-truth-value: verified three-valued nullable/false/true layer; no analytic bridge discharged; no RH/verified-target claim"
