#!/usr/bin/env bash
set -euo pipefail

# Every artefact under docs/analysis/lean must compile under the pinned toolchain
# and must not print sorryAx. The library build is separate: `lake build`.

root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"

if [ -z "${LAKE:-}" ]; then
  if command -v lake >/dev/null 2>&1; then
    LAKE=lake
  elif [ -x "$HOME/.elan/bin/lake" ]; then
    LAKE="$HOME/.elan/bin/lake"
  else
    echo "analysis: lake not found; set LAKE=/path/to/lake"
    exit 2
  fi
fi

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

fail=0
count=0
for file in docs/analysis/lean/*.lean; do
  count=$((count + 1))
  name="$(basename "$file")"
  if ! "$LAKE" env lean "$file" > "$tmp" 2>&1; then
    echo "FAIL $name: does not compile"
    sed -n '1,12p' "$tmp"
    fail=1
    continue
  fi
  if grep -nE '\bsorryAx\b' "$tmp"; then
    echo "FAIL $name: sorryAx in the output"
    fail=1
    continue
  fi
  echo "ok   $name"
done

# Positive control: the axiom audit must still show the tree's remaining sorry.
# If it ever stops showing sorryAx, either the sorry closed (update the docs) or
# the audit stopped reading the right theorems.
if ! "$LAKE" env lean docs/analysis/evidence/axiom-audit.lean > "$tmp" 2>&1; then
  echo "FAIL axiom-audit.lean: does not compile"
  sed -n '1,12p' "$tmp"
  fail=1
elif ! grep -q 'sorryAx' "$tmp"; then
  echo "FAIL axiom-audit.lean: expected the tree's remaining sorry, found none"
  fail=1
else
  echo "ok   axiom-audit.lean (control: sorryAx present, as documented)"
fi

if [ "$fail" -ne 0 ]; then
  echo "analysis: FAILED"
  exit 1
fi
echo "analysis: $count artefact(s) compile with no sorryAx"
