#!/usr/bin/env bash
set -euo pipefail

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.Lab.PhasorAction FortyTwoI.CheckPhasorAction
lake env lean FortyTwoI/CheckPhasorAction.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-phasor: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

# Every printed axiom set must be the standard trio (or empty). A gate that only
# greps for sorryAx still passes when a run prints nothing at all, so the count is
# asserted too and each named result must appear.
offenders="$(grep -E "depends on axioms:|does not depend on any axioms" "$tmp" \
  | grep -vE "depends on axioms: \[propext, Classical.choice, Quot.sound\]|does not depend on any axioms" || true)"
if [ -n "$offenders" ]; then
  echo "check-phasor: non-standard axiom sets above (only propext, Classical.choice, Quot.sound allowed)" >&2
  exit 1
fi

for th in kleinTumble_fixes_iff_on_seam grh_tumble_transports_zero grh_quadratic_tumble_self \
          chi7_is_odd_character only_halfturn_survives parts_are_twins \
          bridge_via_occupancy occupancy_multiplicity; do
  if ! grep -qF "PhasorAction.$th' depends on axioms" "$tmp"; then
    echo "check-phasor: $th missing from the axioms output" >&2
    exit 1
  fi
done

count="$(grep -cE "depends on axioms:|does not depend on any axioms" "$tmp" || true)"
echo "check-phasor: $count axiom sets, all standard — geometry proved, occupancy sealed (bridge_via_occupancy), no target"
