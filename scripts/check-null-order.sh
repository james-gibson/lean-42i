#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.NullOrder FortyTwoI.CheckNullOrder
lake env lean FortyTwoI/CheckNullOrder.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-null-order: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-null-order: verified null-below-zero information order and separate truth order; no analytic bridge discharged; no RH/verified-target claim"
