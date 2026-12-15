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

# A version may use FEWER axioms than the standard trio but never add one, so the gate is
# subset membership, not equality. Requiring the exact trio rejected mirror_is_involutive
# (propext only) and collection_returns (propext + Quot.sound) — constructive results that
# are better than required, not violations.
extra="$(grep -oE "depends on axioms: \[[^]]*\]" "$tmp" | sed 's/.*\[//; s/\]//' \
  | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' \
  | grep -vxE 'propext|Classical.choice|Quot.sound' | sort -u || true)"
if [ -n "$extra" ]; then
  echo "check-phasor: axioms outside the standard trio: $(echo "$extra" | tr '\n' ' ')" >&2
  exit 1
fi

# Named results must actually appear: a run that prints nothing would satisfy the checks above.
for th in kleinTumble_fixes_iff_on_seam grh_tumble_transports_zero grh_quadratic_tumble_self \
          chi7_is_odd_character only_halfturn_survives parts_are_twins \
          bridge_via_occupancy occupancy_multiplicity; do
  if ! grep -qF "PhasorAction.$th' depends on axioms" "$tmp"; then
    echo "check-phasor: $th missing from the axioms output" >&2
    exit 1
  fi
done

count="$(grep -cE "depends on axioms:|does not depend on any axioms" "$tmp" || true)"
echo "check-phasor: $count axiom sets, all within the standard trio — geometry proved, occupancy sealed (bridge_via_occupancy), no target"
