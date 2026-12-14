#!/usr/bin/env node
// Grades a witness receipt against the four-point test.
//
// The receipt is produced by .github/workflows/witness.yml and downloaded from
// the run's artifacts. This check does not decide whether the upstream proof is
// correct — it decides whether the receipt is complete and whether it is about
// the commit we pinned.
//
// Usage: node scripts/check-witness-receipt.mjs receipt.txt

import { readFileSync } from "node:fs";

const PIN = "7a1b34bf167b544e7b6b1ad81679a540e8f8ecc4";

const path = process.argv[2];
if (!path) {
  console.error("usage: node scripts/check-witness-receipt.mjs <receipt.txt>");
  process.exit(2);
}

const fields = Object.fromEntries(
  readFileSync(path, "utf8")
    .split("\n")
    .filter((l) => l.includes("="))
    .map((l) => [l.slice(0, l.indexOf("=")).trim(), l.slice(l.indexOf("=") + 1).trim()]),
);

const failures = [];
const required = ["upstream_sha", "lean_toolchain", "mathlib_rev", "witness_sha256", "axioms"];
for (const k of required) {
  if (!fields[k]) failures.push(`${k}: missing or empty`);
}

if (fields.witness_sha256 && !/^[0-9a-f]{64}$/.test(fields.witness_sha256)) {
  failures.push(`witness_sha256: not a 64-hex sha256 (${fields.witness_sha256 ?? "∅"})`);
}

if (fields.axioms && fields.axioms !== "propext,Classical.choice,Quot.sound") {
  failures.push(`axioms: expected propext,Classical.choice,Quot.sound, got ${fields.axioms}`);
}

if (fields.upstream_sha && fields.upstream_sha !== PIN) {
  failures.push(`upstream_sha: receipt is about ${fields.upstream_sha.slice(0, 12)}, pinned is ${PIN.slice(0, 12)}`);
}

if (fields.lean_toolchain && !/^leanprover\/lean4:v\d+\.\d+\.\d+(-rc\d+)?$/.test(fields.lean_toolchain)) {
  failures.push(`lean_toolchain: not a pinned release string (${fields.lean_toolchain ?? "∅"})`);
}

if (fields.mathlib_rev && !/^[0-9a-f]{40}$/.test(fields.mathlib_rev)) {
  failures.push(`mathlib_rev: not a 40-hex commit (${fields.mathlib_rev ?? "∅"})`);
}

if (failures.length > 0) {
  console.error(`witness receipt: ${failures.length} problem(s)`);
  for (const f of failures) console.error(`  - ${f}`);
  process.exit(1);
}

console.log("witness receipt: complete");
console.log(`  upstream_sha : ${fields.upstream_sha}`);
console.log(`  toolchain    : ${fields.lean_toolchain}`);
console.log(`  mathlib_rev  : ${fields.mathlib_rev}`);
console.log("");
console.log("Four-point status as this receipt can carry it:");
console.log("  1 pinned toolchain      : recorded above");
console.log("  2 zero sorry            : upstream comparator reports it; this receipt does not");
console.log("  3 standard axioms       : `#print axioms witness` line in the job log / axioms.log; recorded in `axioms` above");
console.log("  4 statement agrees with RH : our interface lemma, proved in the lab; re-proved in-job");
console.log(`  witness sha256          : ${fields.witness_sha256}`);
