#!/usr/bin/env bash
set -euo pipefail

# PrimeNumberTheoremAnd 471f10c pins Lean v4.36/Mathlib v4.36 and predates
# Mathlib 3b556f81. Apply the minimal compatibility patch after `lake update`:
# one renamed argument order, one missing import, and three duplicate Finset
# helper names also supplied by TauCeti v4.38.0-rc2.
root="$(cd "$(dirname "$0")/.." && pwd)"
pkg="$root/.lake/packages/PrimeNumberTheoremAnd"
patch_file="$root/patches/PrimeNumberTheoremAnd-471f10c-v4.38.patch"

if [ ! -d "$pkg/.git" ]; then
  echo "patch-deps: $pkg is not a lake package checkout; run 'lake update' first" >&2
  exit 1
fi

if git -C "$pkg" apply --reverse --check "$patch_file" >/dev/null 2>&1; then
  echo "patch-deps: PrimeNumberTheoremAnd already patched"
  exit 0
fi

git -C "$pkg" apply "$patch_file"
echo "patch-deps: applied $(basename "$patch_file")"
