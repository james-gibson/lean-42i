#!/usr/bin/env python3
"""Restore the rh-witness-action release cache into lean-42i's Lake library path.

The witness runner builds upstream `riemann-hypothesis` from source under the same
Lean/Mathlib/TauCeti pins as this repository and publishes delta checkpoints as
`rh-chunk-base-*.tar.gz` on the `rh-chunks-base` release. This script restores the
module outputs into `.lake/build/lib/lean` (where Lean resolves imports), including
the `.olean.server` / `.olean.private` module-system parts, and fetches the TauCeti
modules that the upstream proof imports from TauCeti's public build cache.

Nothing is uploaded. The upstream proof source is not compiled here; the witness
checkpoints are the source-built artifacts.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "james-gibson/rh-witness-action"
TAG = "rh-chunks-base"
PREFIX = "rh-chunk-base-"
LAKE_EXTS = (
    ".olean", ".olean.hash",
    ".olean.server", ".olean.server.hash",
    ".olean.private", ".olean.private.hash",
    ".ilean", ".ilean.hash", ".trace",
)
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)?import\s+(?:all\s+)?(TauCeti(?:\.[\w']+)+)")


def is_lake_artifact(path):
    return path.name.endswith(LAKE_EXTS)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def release_assets():
    token = os.environ.get("GITHUB_TOKEN")
    url = f"https://api.github.com/repos/{REPO}/releases/tags/{TAG}"
    headers = {"User-Agent": "lean-42i-witness-restore", "Accept": "application/vnd.github+json"}
    if token:
        headers["Authorization"] = "Bearer " + token
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=60) as resp:
        release = json.loads(resp.read().decode())
    names = [
        a["name"] for a in release.get("assets", [])
        if a.get("name", "").startswith(PREFIX) and a.get("name", "").endswith(".tar.gz")
    ]
    def run_number(name):
        m = re.search(r"(\d+)\.tar\.gz$", name)
        return int(m.group(1)) if m else -1
    return sorted(names, key=run_number)


def asset_url(name):
    return f"https://github.com/{REPO}/releases/download/{TAG}/{name}"


def copy_member(tf, member, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    src = tf.extractfile(member)
    if src is not None:
        with open(dest, "wb") as out:
            shutil.copyfileobj(src, out, 1 << 20)


def restore_legacy_asset(name, target):
    """Old deltas flattened olean artifacts to olean/<basename>; map via state.added."""
    url = asset_url(name)
    with tempfile.TemporaryDirectory(prefix="rh-witness-asset-") as tmp:
        tmp = pathlib.Path(tmp)
        req = urllib.request.Request(url, headers={"User-Agent": "lean-42i-witness-restore"})
        with urllib.request.urlopen(req, timeout=300) as resp:
            with tarfile.open(fileobj=resp, mode="r|gz") as tf:
                for member in tf:
                    p = member.name.lstrip("./")
                    if not member.isfile():
                        continue
                    if p == "state.json":
                        (tmp / "state.json").write_bytes(tf.extractfile(member).read())
                    elif p.startswith("olean/"):
                        copy_member(tf, member, tmp / "olean" / p[len("olean/"):])
        state_file = tmp / "state.json"
        if not state_file.is_file():
            return 0
        added = json.loads(state_file.read_text()).get("added", {}) or {}
        olean_dir = tmp / "olean"
        recovered = set()
        copied = 0
        for module, witness in added.items():
            stem = pathlib.Path(*module.split("."))
            leaf = stem.name
            nested_any = any((olean_dir / stem.parent / (leaf + ext)).is_file() for ext in LAKE_EXTS)
            flat_ok = True
            if not nested_any:
                flat_olean = olean_dir / (leaf + ".olean")
                want = (witness or {}).get("olean_sha256")
                if flat_olean.is_file() and want and sha256_file(flat_olean) != want:
                    flat_ok = False
            for ext in LAKE_EXTS:
                nested = olean_dir / stem.parent / (leaf + ext)
                flat = olean_dir / (leaf + ext)
                if nested.is_file():
                    src = nested
                elif flat_ok and flat.is_file():
                    src = flat
                else:
                    continue
                dest = target / stem.parent / (leaf + ext)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dest)
                recovered.add(src)
                copied += 1
        if olean_dir.is_dir():
            for path in olean_dir.rglob("*"):
                if not path.is_file() or path in recovered or not is_lake_artifact(path):
                    continue
                rel = path.relative_to(olean_dir)
                if len(rel.parts) == 1:
                    continue
                dest = target / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, dest)
                copied += 1
        return copied


def restore_nested_asset(name, target):
    """New deltas preserve module-relative paths under olean/; stream directly into target."""
    url = asset_url(name)
    req = urllib.request.Request(url, headers={"User-Agent": "lean-42i-witness-restore"})
    copied = 0
    with urllib.request.urlopen(req, timeout=600) as resp:
        with tarfile.open(fileobj=resp, mode="r|gz") as tf:
            for member in tf:
                p = member.name.lstrip("./")
                if not member.isfile() or not p.startswith("olean/"):
                    continue
                rel = p[len("olean/"):]
                if not is_lake_artifact(pathlib.Path(rel)):
                    continue
                copy_member(tf, member, target / rel)
                copied += 1
    return copied


def restore_witness(target):
    target = pathlib.Path(target)
    target.mkdir(parents=True, exist_ok=True)
    names = release_assets()
    total = 0
    for name in names:
        m = re.search(r"(\d+)\.tar\.gz$", name)
        n = int(m.group(1)) if m else 0
        # Up to run 54 the old checkpoint copied flattened basenames; run 57 onward
        # stores module-relative paths (including top-level Main/Statements).
        if n <= 54:
            count = restore_legacy_asset(name, target)
        else:
            count = restore_nested_asset(name, target)
        total += count
        print(f"[witness] {name}: {count} files", flush=True)
    print(f"[witness] restored {len(names)} assets, {total} artifact copies into {target}")


def fetch_tauceti():
    """Fetch the TauCeti modules imported by the upstream witness closure."""
    module_file = ROOT / "witness" / "tauceti-modules.txt"
    if not module_file.is_file():
        return
    lake = shutil.which("lake")
    if not lake:
        sys.exit("restore-witness: lake is not on PATH; install/activate elan first")
    print("[witness] fetching TauCeti cache mappings", flush=True)
    subprocess.run([
        lake, "cache", "get", "--package", "TauCeti",
        "--service", "TauCetiProject-TauCeti-trusted", "--mappings-only",
    ], cwd=ROOT, check=True)
    modules = [line.strip() for line in module_file.read_text().splitlines() if line.strip()]
    tau_lib = ROOT / ".lake" / "packages" / "TauCeti" / ".lake" / "build" / "lib" / "lean"
    missing = []
    for module in modules:
        olean = tau_lib.joinpath(*module.split(".")).with_suffix(".olean")
        if not olean.is_file():
            missing.append(module)
    print(f"[witness] TauCeti modules listed {len(modules)}, missing {len(missing)}", flush=True)
    for i in range(0, len(missing), 400):
        batch = missing[i:i + 400]
        print(f"[witness] fetching TauCeti {i + 1}-{i + len(batch)}", flush=True)
        subprocess.run([lake, "build", "--try-cache", *batch], cwd=ROOT, check=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--target", default=str(ROOT / ".lake" / "build" / "lib" / "lean"))
    p.add_argument("--no-tauceti", action="store_true")
    p.add_argument("--tauceti-only", action="store_true")
    args = p.parse_args()
    if not args.tauceti_only:
        restore_witness(args.target)
    if not args.no_tauceti:
        fetch_tauceti()


if __name__ == "__main__":
    main()
