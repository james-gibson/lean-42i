import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'

/**
 * Turn a successful CI build into a candidate receipt for the 42i ledger.
 *
 * The receipt is evidence, not a proof: it records the pins, the build result, the
 * `sorry` count, the axioms printed by `#print axioms`, and the run that produced it.
 * The ledger's `add-version` validates it; a skeleton with an open hypothesis stays
 * conditional and never marks the RH target proved.
 */

const root = process.cwd()
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex')
const statementHash = (value) =>
  sha256(Buffer.from(`${String(value).replace(/\r\n/g, '\n').trim()}\n`))
const read = (path) => readFileSync(resolve(root, path))
const text = (path) => read(path).toString('utf8')

function walk(dir) {
  const out = []
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name)
    if (entry.isDirectory()) out.push(...walk(full))
    else out.push(full)
  }
  return out
}

const leanFiles = walk(join(root, 'FortyTwoI')).filter((file) => file.endsWith('.lean'))
const stripComments = (source) =>
  source.replace(/\/-[\s\S]*?-\//g, ' ').replace(/--[^\n]*/g, ' ')
const sorryCount = leanFiles.reduce((total, file) => {
  const matches = stripComments(text(file)).match(/\bsorry\b/g)
  return total + (matches?.length ?? 0)
}, 0)

const statement = text('statement.txt').trim()
const analytic = existsSync(join(root, 'FortyTwoI/Analytic.lean'))
const proofPath = analytic ? 'FortyTwoI/Analytic.lean' : 'FortyTwoI/Basic.lean'
const normalizedStatement = statement.replace(/\s+/g, ' ').trim()
const normalizedSource = text(proofPath).replace(/\s+/g, ' ').trim()
if (!normalizedSource.includes(normalizedStatement)) {
  console.error(`receipt: statement.txt does not appear in ${proofPath}`)
  process.exit(1)
}

const check = text('check.out')
let axioms
if (/does not depend on any axioms/.test(check)) {
  axioms = []
} else {
  const match = check.match(/depends on axioms:\s*\[([^\]]*)\]/)
  axioms = match ? match[1].split(',').map((axiom) => axiom.trim()).filter(Boolean) : ['UNPARSED']
}

const specPath = 'specs/2026-12-05-15aab2a4.md'
const commit = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim()
const repo = process.env.GITHUB_REPOSITORY
  ? `https://github.com/${process.env.GITHUB_REPOSITORY}`
  : 'https://github.com/james-gibson/lean-42i'
const runUrl =
  process.env.RUN_URL || 'https://github.com/james-gibson/lean-42i/actions'

const hasMathlib = text('lakefile.toml').includes('name = "mathlib"')
let mathlib = null
if (hasMathlib) {
  if (!existsSync(join(root, 'lake-manifest.json'))) {
    console.error('receipt: mathlib is required but lake-manifest.json is missing')
    process.exit(1)
  }
  const manifest = JSON.parse(text('lake-manifest.json'))
  const pkg = (manifest.packages ?? []).find((entry) => entry.name === 'mathlib')
  mathlib = pkg?.rev ?? pkg?.commit ?? null
  if (!mathlib) {
    console.error('receipt: lake-manifest.json has no resolved mathlib commit')
    process.exit(1)
  }
}

const command = hasMathlib
  ? 'lake update && lake exe cache get && lake build && lake env lean FortyTwoI/Check.lean'
  : 'lake build && lake env lean FortyTwoI/Check.lean'

const receipt = {
  schema: 1,
  id: analytic ? '0.3.0' : hasMathlib ? '0.2.0' : '0.1.0',
  date: new Date().toISOString().slice(0, 10),
  title: analytic
    ? 'Analytic target — the exact statement'
    : hasMathlib
      ? 'Skeleton with mathlib — the conditional interface (abstract carriers)'
      : 'Skeleton — the conditional interface (abstract carriers)',
  status: analytic ? (sorryCount === 0 ? 'verified' : 'draft') : 'conditional',
  summary: analytic
    ? sorryCount === 0
      ? 'Proves the ledger target on mathlib’s riemannZeta; no sorry remains; standard axiom, hypothesis, receipt and target checks still apply.'
      : 'States the ledger target on mathlib’s riemannZeta. The proof is incomplete while sorry remains; the ledger refuses a sorry receipt.'
    : hasMathlib
      ? 'Machine-checks the implication H_pos ⇒ zero departure on abstract carriers, with mathlib v4.36.0 pinned. It does not formalize ζ, Ξ, or the ledger target.'
      : 'Machine-checks the implication H_pos ⇒ zero departure on abstract carriers. It does not formalize ζ, Ξ, or the ledger target.',
  spec: {
    path: specPath,
    sha256: sha256(read(specPath)),
  },
  proof: {
    repo,
    commit,
    path: proofPath,
    toolchain: text('lean-toolchain').trim(),
    mathlib,
  },
  theorem: {
    name: analytic
      ? 'FortyTwoI.Analytic.riemann_invariance_42i'
      : 'FortyTwoI.riemann_invariance_42i',
    statement,
    statement_sha256: statementHash(statement),
  },
  ...(analytic ? { target: 'riemann-invariance-42i' } : {}),
  checks: {
    build: 'pass',
    sorry_count: sorryCount,
    axioms,
    allowed_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    run_url: runUrl,
    built_at: new Date().toISOString(),
    command,
  },
  hypotheses: analytic ? (sorryCount === 0 ? [] : ['H_pos_sign']) : ['H_pos', 'H_cal'],
}

writeFileSync(join(root, 'receipt.json'), `${JSON.stringify(receipt, null, 2)}\n`, 'utf8')
console.log(`receipt: wrote receipt.json (${sorryCount} sorry, ${axioms.length} axiom(s))`)
console.log(`  statement ${receipt.theorem.statement_sha256}`)
