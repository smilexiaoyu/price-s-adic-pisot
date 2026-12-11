#!/usr/bin/env python3
"""Export the freshly rebuilt theorem roots, then check the entire export.

  lake env python3 scripts/export_and_check.py .verification/fresh

On a host without the sandbox required by `lake check`, the explicit
--no-sandbox option forwards --inadvisably-no-sandbox. The resulting receipt
records this reduced isolation. It does not claim a sandboxed verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def sha256(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            value.update(block)
    return value.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_directory", type=Path)
    parser.add_argument("--no-sandbox", action="store_true")
    args = parser.parse_args()
    out = args.build_directory.resolve()
    build = json.loads((out / "build-receipt.json").read_text())
    if build.get("status") != "all_local_sources_rebuilt_and_audited":
        raise SystemExit("A successful fresh-source build receipt is required.")
    for relative, expected in build["source_sha256"].items():
        if sha256(out / relative) != expected:
            raise SystemExit(f"Changed verified source: {relative}")
    for item in build["modules"]:
        relative = Path(*item["module"].split(".")).with_suffix(".olean")
        if sha256(out / relative) != item["olean_sha256"]:
            raise SystemExit(f"Changed verified compiled module: {relative}")
    env = dict(os.environ)
    env.update(json.loads((out / "env.json").read_text()))
    targets = ["CommonMatrix.pureDiscreteConjecture",
               "CommonMatrix.PisotFamily.torus_realizations"]
    export = out / "proof.ndjson"
    started = time.monotonic()
    with export.open("wb") as stream:
        subprocess.run(["leanexport", "CommonMatrix", "--", *targets], cwd=out,
                       env=env, stdout=stream, check=True)
    receipt = {"roots": targets, "export_bytes": export.stat().st_size,
               "export_sha256": sha256(export), "sandbox_disabled": args.no_sandbox,
               "source_manifest_sha256": sha256(out / "build-receipt.json")}
    print(json.dumps(receipt, indent=2), flush=True)
    command = ["lake", "check", "--paranoid", "--json", f"--from-export={export}"]
    if args.no_sandbox:
        command.append("--inadvisably-no-sandbox")
    with (out / "paranoid-check.log").open("w") as stream:
        result = subprocess.run(command, cwd=out, env=env, stdout=stream,
                                stderr=subprocess.STDOUT)
    receipt.update({"command": command, "exit_code": result.returncode,
                    "seconds_including_export": round(time.monotonic() - started, 3),
                    "checker_log_sha256": sha256(out / "paranoid-check.log")})
    (out / "export-check-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print((out / "paranoid-check.log").read_text(), flush=True)
    print("CHECK_EXIT", result.returncode, flush=True)
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
