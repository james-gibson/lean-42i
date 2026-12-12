#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.AlarmLatch FortyTwoI.CheckAlarmLatch
lake env lean FortyTwoI/CheckAlarmLatch.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-alarm-latch: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

echo "check-alarm-latch: pull-low/pull-high latch, 4-tick cycle, reactant ± pair, trace index; no ζ/RH or complexity claim"
