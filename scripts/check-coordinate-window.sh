#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.CoordinateWindow FortyTwoI.CheckCoordinateWindow
lake env lean FortyTwoI/CheckCoordinateWindow.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-coordinate-window: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-coordinate-window: verified coordinate-window layer; geometric real-part reflections only; no BSD/Faltings/L-function claim; no RH/verified-target claim"
