#!/usr/bin/env bash
set -euo pipefail

# Integration gate: not a version record. It asks one question - do the published
# versions coexist, and what does their union prove that no single branch could?
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT

lake build FortyTwoI.CheckIntegration
lake env lean FortyTwoI/CheckIntegration.lean > "$tmp"
cat "$tmp"

if grep -nE '\bsorryAx\b|\bnative_decide\b|\bUNPARSED\b' "$tmp"; then
  echo "check-integration: blocked output; no sorryAx, native_decide, or UNPARSED" >&2
  exit 1
fi

extra="$(grep -oE "depends on axioms: \[[^]]*\]" "$tmp" | sed 's/.*\[//; s/\]//' \
  | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' \
  | grep -vxE 'propext|Classical.choice|Quot.sound' | sort -u || true)"
if [ -n "$extra" ]; then
  echo "check-integration: axioms outside the standard trio: $(echo "$extra" | tr '\n' ' ')" >&2
  exit 1
fi

# Each listed result must appear: the union of the versions is only meaningful if every
# cross-version result actually elaborated. A result with no axioms prints
# "does not depend on any axioms" - that is a pass, not a missing line.
for th in FortyTwoI.Integration.mGRH_zeta FortyTwoI.Integration.mGRH_zeta_off_seam_is_real FortyTwoI.Integration.rh_from_mGRH_and_perspective FortyTwoI.Integration.mGRH_needs_a_perspective FortyTwoI.Integration.rh_chartfree_implies_untumbled FortyTwoI.Integration.untumbled_iff_seam FortyTwoI.Integration.trace_twin FortyTwoI.Integration.trace_conj FortyTwoI.Integration.trace_klein FortyTwoI.Integration.level_invariant_under_kleinTumble FortyTwoI.Integration.h_bridge_iff_h_pos FortyTwoI.Integration.h_pos_iff_seam FortyTwoI.Integration.h_bridge_iff_untumbled FortyTwoI.Integration.bridge_zeroes_every_rotation FortyTwoI.Integration.four_ticks_are_a_turn FortyTwoI.Integration.four_ticks_of_period FortyTwoI.Integration.half_turn_of_period FortyTwoI.Integration.half_turn_is_two_point_five FortyTwoI.Integration.tickPhase_two FortyTwoI.Integration.tickPhase_four FortyTwoI.Integration.half_tick_is_twin FortyTwoI.Integration.full_tick_is_id FortyTwoI.Integration.tumble_fixes_departure_iff FortyTwoI.Integration.tumble_moves_departure_of_ne_zero FortyTwoI.Integration.tumble_fixes_wobble FortyTwoI.Integration.zero_phasor_is_constant FortyTwoI.Integration.zero_phasor_eq_anchor FortyTwoI.Integration.wobble_eq_abs_departure FortyTwoI.Integration.wobble_trips_iff FortyTwoI.Integration.neutral_wobble_iff FortyTwoI.Integration.departure_pair_sums_to_zero FortyTwoI.Integration.departure_klein_pair_sums_to_zero FortyTwoI.Integration.departure_zero_twin FortyTwoI.Integration.departure_zero_klein FortyTwoI.Integration.departure_zero_iff_klein_fixed FortyTwoI.Integration.tumble_maintains_phase FortyTwoI.StripFromMathlib.mathlib_from_strip FortyTwoI.StripFromMathlib.strip_iff_mathlib; do
  if ! grep -qE "$th' (depends on axioms|does not depend on any axioms)" "$tmp"; then
    echo "check-integration: $th missing from the axioms output" >&2
    exit 1
  fi
done

echo "check-integration: 0.38.0 + 0.39.0 + phasor coexist; 38 cross-version results (incl. chart-free RH <-> strip, H_bridge <-> H_pos <-> seam <-> un-tumbled), axioms within the trio"
