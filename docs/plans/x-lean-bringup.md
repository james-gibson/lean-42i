# 42i plan — bring up x-lean for the recompile wave

**Statement.** Start the x-lean witness runner on this node, on loopback, so a
batch of 42i recompiles can be witnessed instead of run blind.

**Scope.** This machine (macOS, arm64, 10 CPUs, 59 GiB free), the x-lean package
at `~/projects/personal/lemon-x-files/packages/x-lean`, Lean from elan, and the
four 42i modules in `~/projects/lean-42i`.

**Invariant.** The server binds `127.0.0.1` only; it opens no outbound
connection; a witness is emitted only from a passing compile whose import
hashes verify; the ledger is SQLite under the work root and the CAS is
content-addressed under the artifacts root.

**Verifier.** `python3 tests/test_server.py` (pre-flight), then `lean.status`
after launch, then one witnessed compile of a 42i module.

**Regulatory source.** The Lean build-surface SDS (`~/projects/42i/sheets/lean-42i.md`)
together with the x-lean surface sheet (`lab-safety/sheets/x-lean.md`), and the
42i witness/claim distinction.

**Permission class.** Standard on loopback. Elevated for a non-loopback bind or
an off-host caller; neither is in this plan.

**42i position.** Rung 0: loopback, local, one node. Reading status is `R` and
charges nothing; compiling is `X`/`W` and is charged to the node's compile
slots. No 42i distance is claimed here; the office states the requirement, and
`janitor` would price it.

**Stash.** Saved as an untracked file; not committed.

## Steps, each with a stop condition

### 0. Pre-flight (`R`)

```sh
cd ~/projects/personal/lemon-x-files/packages/x-lean
python3 tests/test_server.py
```

The pure tests (ordinal, plan, conflict, link) need no Lean.
**Stop if any test fails.** Do not start a daemon to debug a pure rule.

### 1. Roots (`W`)

```sh
mkdir -p ~/projects/personal/lemon-x-files/state/x-lean/{work,store,artifacts}
```

Under the repository, not `/tmp`: the ledger and CAS are records, the work and
store are scratch.

### 2. Launch (`X`)

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 server.py \
  --listen 127.0.0.1:9092 \
  --node macos \
  --work     ~/projects/personal/lemon-x-files/state/x-lean/work \
  --store    ~/projects/personal/lemon-x-files/state/x-lean/store \
  --artifacts ~/projects/personal/lemon-x-files/state/x-lean/artifacts \
  --ledger   ~/projects/personal/lemon-x-files/state/x-lean/ledger.db \
  --lean "$HOME/.elan/bin/lean" \
  --max-parallel 8
```

`--max-parallel` below the 10 CPUs on purpose: the recompiles share the machine.
**Stop if the bind is not loopback.**

### 3. Verify (`R`)

```sh
lsof -nP -iTCP:9092 -sTCP:LISTEN
```

then `initialize` + `lean.status` over the streamable-HTTP MCP endpoint and
confirm: node identity, Lean version/commit, and the work/store/artifacts/ledger
roots. **Stop if the reported toolchain is not the one you intended** (the
`lean` shim resolves per directory: v4.36.0 inside `lean-42i`, v4.37.0 outside).

### 4. Smoke witness (`X`/`W`)

Compile one trivial module through `lean.compile`, then `lean.reassemble` and
`lean.claim`. Confirm the witness carries `olean_sha256`, a fingerprint and the
standard axioms.
**Stop on any axiom outside** `propext`, `Classical.choice`, `Quot.sound`.

### 5. The recompile wave

For each of `WobbleWavePipeline`, `WobbleChain`, `WobbleBridge`, `LedgerBridge`:
`lean.plan`, then `lean.compile` per module with its import closure, then
`lean.reassemble`. Our oleans are small (`WobbleChain` 2.0M, `WobbleBridge`
1.7M, `WobbleWavePipeline` 1.4M, `LedgerBridge` 63K) but the closure is
Mathlib's 6.2G of oleans; the fingerprint, not the artifact hash, decides
staleness.

### 6. Teardown (`W`)

Stop the process. `work` and `store` are scratch; `artifacts` and `ledger.db`
are the durable record.

## Hazards (from the SDS)

`R` read · `W` write (`state/x-lean`) · `X` exec (elaboration) · no `E`
in-surface, no `H`. The source is the reviewed 42i repository, not a caller's.
The only irreversible act is deleting a local olean already verified in the CAS;
eviction never deletes the CAS copy.
