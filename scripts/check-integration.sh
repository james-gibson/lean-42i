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

# All four must appear: the union of the versions is only meaningful if every
# cross-version result actually elaborated.
for th in mGRH_zeta mGRH_zeta_off_seam_is_real rh_from_mGRH_and_perspective mGRH_needs_a_perspective rh_chartfree_implies_untumbled untumbled_iff_seam; do
  if ! grep -qF "Integration.$th' depends on axioms" "$tmp"; then
    echo "check-integration: $th missing from the axioms output" >&2
    exit 1
  fi
done

echo "check-integration: 0.38.0 + 0.39.0 + phasor coexist; 6 cross-version results (incl. chart-free RH -> un-tumbled), axioms within the trio"
