#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake env lean FortyTwoI/Check42i.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-42i: blocked output; verified checks must not contain sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-42i: verified 42i checks; no RH target required"
