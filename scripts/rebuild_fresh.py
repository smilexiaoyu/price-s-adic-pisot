#!/usr/bin/env python3
"""Rebuild the complete local dependency cone without using any local oleans.

With a conventional Lake project:
  lake env python3 scripts/rebuild_fresh.py .verification/fresh

For a source-free Mathlib cache, pass the cache directories as separate
--dependency-dir arguments. Only Lean's own core and these explicit external
directories are searched. This script never modifies a dependency directory.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
ROOTS = ["CommonMatrix", "Price"]


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(1 << 20), b""):
            h.update(part)
    return h.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dependency-dir", action="append", default=[], type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    if out == ROOT or (out.exists() and any(out.iterdir())):
        raise SystemExit("The output must be a fresh, empty directory, distinct from the project.")
    out.mkdir(parents=True, exist_ok=True)

    sources = {"CommonMatrix": ROOT / "CommonMatrix.lean", "Price": ROOT / "Price.lean"}
    for namespace in ["Price", "CommonMatrix"]:
        for path in (ROOT / namespace).rglob("*.lean"):
            module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            sources[module] = path
    edges = {name: IMPORT.findall(path.read_text()) for name, path in sources.items()}
    order: list[str] = []
    active: set[str] = set()
    done: set[str] = set()

    def visit(name: str) -> None:
        if name in done:
            return
        if name in active:
            raise RuntimeError(f"Import cycle at {name}")
        active.add(name)
        for dependency in edges[name]:
            if dependency in sources:
                visit(dependency)
            elif dependency.startswith(("Price.", "CommonMatrix.")):
                raise RuntimeError(f"Missing local source: {dependency}")
        active.remove(name)
        done.add(name)
        order.append(name)

    for name in ROOTS:
        visit(name)
    before = {str(sources[name].relative_to(ROOT)): digest(sources[name]) for name in order}
    for relative in before:
        destination = out / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, destination)
    shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
    shutil.copyfile(ROOT / "CommonMatrixAudit.lean", out / "Audit.lean")

    external = [path.resolve() for path in args.dependency_dir]
    if not external:
        external = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        own = {ROOT, (ROOT / ".lake/build/lib/lean").resolve()}
        external = [path for path in external if path not in own]
    for path in external:
        if (path / "Price").exists() or (path / "CommonMatrix").exists():
            raise SystemExit(f"Refusing a dependency path containing project modules: {path}")
        if not path.is_dir():
            raise SystemExit(f"Missing dependency path: {path}")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *external]))
    receipt = {
        "lean": subprocess.check_output(["lean", "--version"], env=env, cwd=out, text=True).strip(),
        "source_sha256": before,
        "dependency_directories": list(map(str, external)),
        "module_order": order,
        "modules": [],
    }
    (out / "module-order.txt").write_text("\n".join(order) + "\n")
    (out / "logs").mkdir()
    for index, name in enumerate(order, 1):
        relative = Path(*name.split(".")).with_suffix(".lean")
        output = relative.with_suffix(".olean")
        command = ["lean", "-j1", "-DwarningAsError=true", "-o", str(output), str(relative)]
        log = out / "logs" / f"{name}.log"
        print(f"[{index}/{len(order)}] {name}", flush=True)
        started = time.monotonic()
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        item = {"module": name, "exit_code": result.returncode,
                "seconds": round(time.monotonic() - started, 3), "command": command}
        if result.returncode == 0:
            item["olean_sha256"] = digest(out / output)
        receipt["modules"].append(item)
        (out / "build-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if result.returncode != 0:
            print(log.read_text(), flush=True)
            raise SystemExit(result.returncode)

    after = {relative: digest(ROOT / relative) for relative in before}
    if before != after:
        raise SystemExit("Source changed during verification; do not use this receipt.")
    with (out / "axioms.txt").open("w") as stream:
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "Audit.lean"], cwd=out,
                       env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
    audit = (out / "axioms.txt").read_text()
    if "sorryAx" in audit:
        raise SystemExit("Axiom audit contains sorryAx")
    receipt["axiom_audit_exit_code"] = 0
    receipt["axiom_audit_sha256"] = digest(out / "axioms.txt")
    receipt["status"] = "all_local_sources_rebuilt_and_audited"
    (out / "build-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    (out / "env.json").write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"]}, indent=2) + "\n")
    print(f"SUCCESS: {len(order)} local modules rebuilt from source; axiom audit completed.", flush=True)


if __name__ == "__main__":
    main()
