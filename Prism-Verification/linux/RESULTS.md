# Verification record • 11 December 2026

The environment was an existing OrbStack Debian GNU/Linux 13 guest on AArch64. The source and project output directories were fresh. No local project object, symbolic link or `.lake` directory was present in the input. The 231 prior local files, 30 geometry modules, umbrella and three audits were all compiled. No changes were made to the frozen Lean sources. [Machine-readable summary](run.json)

## Results

| Stage | Result | Time |
| --- | --- | --- |
| Project compilation | 265 of 265 local files, 265 recorded object digests | 705 s |
| Axiom audits | 19 declarations, all three reports byte-identical to the earlier macOS reports | Included in compilation |
| Export | Three complete dependency closures with byte counts and SHA-256 equal to macOS | 246 s |
| Sandboxed replay | 18 acceptances across three exports and six checkers | 2374 s wall time |

| Export | Bytes | UTC start | UTC end | Seconds | Acceptances |
| --- | ---: | --- | --- | ---: | ---: |
| [full](evidence/full.stdout) | 466,217,161 | 13:03:31 | 13:38:50 | 2119 | 6/6 |
| [explicit](evidence/explicit.stdout) | 466,514,022 | 13:06:02 | 13:41:57 | 2155 | 6/6 |
| [examples](evidence/examples.stdout) | 466,489,300 | 13:07:12 | 13:43:05 | 2153 | 6/6 |

Replay sessions overlapped. The wall time runs from the first recorded start through the last recorded end. The six names are Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. Each export uses the same toolchain and much of the same proof graph. The count is a count of checker runs, without any statistical independence claim.

Each group has `.start`, `.end`, `.stdout`, `.stderr`, `.exit`, `.sha256` and Linux cgroup memory-event samples `.before` and `.after` under [evidence](evidence/). See [an observed bubblewrap command line](evidence/bubblewrap-observation.txt) for the first group and [binary digests](evidence/checkers.sha256). The `--json` invocation in this version emitted text. The raw streams are preserved. The summary in `run.json` is derived from the evidence, separate from Lake output.

## Proof exports

### full

```sh
leanexport Adic.Full -- Prism.full Prism.Frame.mass_formula > full.ndjson
sha256sum full.ndjson
lake check --paranoid --json --from-export="$PWD/full.ndjson"
```

SHA-256 `03bc72811c0918cc488d26712240c283a18751c9504742cfad4057bd419e12b4`. [Output](evidence/full.stdout) · [Diagnostics](evidence/full.stderr) · [Status](evidence/full.exit)

### explicit

```sh
leanexport Adic -- Prism.explicit_real_padic Prism.all_directives Prism.Frame.realPadic Prism.determinant_two Prism.unary_obstruction > explicit.ndjson
sha256sum explicit.ndjson
lake check --paranoid --json --from-export="$PWD/explicit.ndjson"
```

SHA-256 `7d9dd005a7892d56d196718194635d313fea5ff4083d54b83fd0c48f601538c4`. [Output](evidence/explicit.stdout) · [Diagnostics](evidence/explicit.stderr) · [Status](evidence/explicit.exit)

### examples

```sh
leanexport Adic.TwoPrimes -- Prism.Frame.infinite_component Prism.TwoPrimes.two_places Prism.TwoPrimes.different Prism.TwoPrimes.all_orders > examples.ndjson
sha256sum examples.ndjson
lake check --paranoid --json --from-export="$PWD/examples.ndjson"
```

SHA-256 `3a16480a3df92680ecd12178effd92a73b7d39b709efd986fb645c913e23ec79`. [Output](evidence/examples.stdout) · [Diagnostics](evidence/examples.stderr) · [Status](evidence/examples.exit)


The first command in each block assumes a completed build and a matching `LEAN_PATH`. For replay alone, obtain the matching export, verify its digest, unset `LEAN_PATH` and use the final command in a clean directory with the pinned Linux toolchain on the executable path. Disk paths in the transcripts describe the original guest. The portable driver chooses paths under a fresh destination.

## Record map

- [Build transcript](evidence/build.log) records the Linux release, tool versions, initial state, actual dependency-respecting completion order, comparisons, axiom lists, and elapsed seconds. See [scheduler](build.sh), [graph generator](order.py), [module graph](dag) and [local object inventory](evidence/objects.sha256).
- [Official toolchain archive hash](evidence/linux-release.sha256) identifies the Linux release. The guest used the Linux binaries and core artifacts. The project’s 119 direct Mathlib imports used a staged cache from the host at the [nine pinned revisions](evidence/deps.lock). The [external inventory](evidence/external.sha256) records 3,820 external modules, with five files per module. This was a project-level clean build. No independent build of Mathlib or of the compiler was performed. The cache inventory records inputs, without authenticating the provenance of each binary.
- Linux [Audit](logs/Audit.log), [AuditFull](logs/AuditFull.log) and [AuditExamples](logs/AuditExamples.log) expose the declarations that were inspected. All listed axioms belong to `propext`, `Classical.choice` and `Quot.sound`. The 19 axiom reports and the eleven named export roots have different scopes. A root carries its transitive dependency closure.
- [Export transcript](evidence/export.log) lists the exact commands in the build environment. The [first replay script](replay.sh) skips assigned groups. Separate workers [explicit](replay-explicit.sh) and [examples](replay-examples.sh) used a temporary RUNNING marker, replaced by the numeric exit status on completion. These scripts document the recorded environment and scheduling. Use the root Python driver on a new machine.
- The root manifest checks files at rest. The exact original project manifest is retained as `evidence/original-project.sha256`. In the editorial release only the prose in `project/PROVENANCE.md` and its checksum changed within the project. The original shell script still pins the historical manifest; use the portable driver for a fresh build of this release. The old reports under [the original project](../project/verification/) remain historical inputs. Only the new Linux reports underpin the sandbox results in this table.

## Scope of the result

The new run covers the Lean proof terms reached from the listed roots. It does not mechanically certify the identification with the original literature in (6), the number-field comparison (7) or the stepped tiling and subdivision in (8)–(11). For those arguments, see [the independent reading guide](../REVIEW.md).
