#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.UniqueNull FortyTwoI.CheckUniqueNull
lake env lean FortyTwoI/CheckUniqueNull.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-unique-null: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-unique-null: null phase 1/2 is unique for the involution (departure odd, wobble isometric)"
