#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Prepayment FortyTwoI.CheckPrepayment
lake env lean FortyTwoI/CheckPrepayment.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-prepayment: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-prepayment: verified conditional prepayment checks; h_bridge remains explicit; no rendered/RH/verified-target claim"
