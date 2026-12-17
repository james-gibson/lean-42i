# Synthesis

The one-line result: **RH is exactly the statement that the zeros occupy the
fixed set of the mirror.**

```
RHStatement ↔ H_pos ↔ I42Statement ↔ H_bridge
```

All four are proved equivalent unconditionally (`rh_iff_h_pos`, `i42_iff_h_pos`,
`rh_iff_i42`, `h_bridge_iff_h_pos`). None of them decides occupancy.

## The structural law

Every apparent contradiction in this work was a frame change, and every frame
change is one of two kinds:

| kind | example | behaviour |
| --- | --- | --- |
| **mirror** (invertible) | dual order, conjugation, tumble, 42-shift, 360-ring | properties come back, with a proved translation |
| **enlargement** (one-way) | ℕ → ℤ[i], constant → 0 | properties are genuinely lost |

A pun is a mirror; a long-running confusion is an enlargement treated as a
mirror. The resolution is always: exhibit the map, prove what transfers, never
merge the names.

## The plane

- The address `s ↦ (Wobble s, |Im s|)` is an exact classifier: its fibers are
  exactly the Klein orbits (`mem_kleinOrbit_iff`), so the quotient is a quadrant
  (`address_surjective`, `continuous_address`).
- It is a continuous surjection, not an injective address: circles are coarser
  than orbits (`radius_not_injective`).
- The null set is the reference line and is nonempty before any zero exists
  (`null_set_nonempty`); occupancy is `H_pos` (`occupies_nontrivialZero_iff`).
- Charges pair: any off-line zero comes with a `±` twin (`analytic_charges_pair`),
  so one-sided and two-sided failure coincide (`h_pos_sign_iff_h_pos`).
- Adding mirrors shrinks the invariants: the Klein fold has exactly two
  (`Wobble`, `|Im|`), and the negation kills `Wobble` while keeping `|Im|`.

## The arithmetic layer

Euler product and radical algebra are unconditional (`survivor_eq_prod`,
`survivor_radical`, `1/rad ≤ survivor`), and the prime product equals `6/π²`
(`tprod_primes_inv_sq`, `tprod_primes_inv_sq_real`). Prime triples are the
trivial abc case (`rad(abc) = abc ≥ c`); the `K = 1 ± 1` split gives `K = 2`
(valid) or `K = 0` (null branch, impossible).

## What is open, by name

`H_bridge` / RH · `P = NP` · `ABCConjecture` · `ResidualBoundedByPNT` · the
last list → `Nat.Primes` bookkeeping link of the Euler-product chain.

The honest bottom line: the framework states RH exactly in four forms and
proves everything around it, but does not decide whether ζ's zeros occupy the
seam.
