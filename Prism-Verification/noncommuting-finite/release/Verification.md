# Verification record

The recorded run used Lean 4.36.0 on macOS arm64, with nine locked external dependency checkouts. It rebuilt the local project into an empty output directory. It was not a Linux rebuild or a source rebuild of Lean and Mathlib.

| Check | Result |
| --- | --- |
| Clean source rebuild, warnings treated as errors | 308 modules, with matching source hashes |
| Main proof axiom audit | 49 entries; only `propext`, `Classical.choice`, `Quot.sound` |
| Lean kernel replay of each added module | 28 checked, 0 failed |
| Lean default kernel and Nanoda on the same five-root export | Both accepted; Nanoda checked 63,294 declarations |
| Finite integer matrix regression | All cases matched |

The export's SHA-256 and exact root names are in `evidence/export.json`. The export itself is not committed. The clean-build receipt replaces only its first line's private absolute directory prefixes with placeholders; module rows, hashes and audit results are unchanged. Do not infer a new proof replay from `python3 check.py`, which only checks the source and receipt consistency and repeats the integer regression.

## Optional proof replays

After the source rebuild, use its **local**, unredacted log to recover its dependency search paths. The installed toolchain must include `leanchecker`, `leanexport` and `nanoda_bin` for both replay modes.

```sh
export LEAN_PATH="$(python3 -c 'from pathlib import Path; print(Path("../higher-clean/clean.log").read_text().splitlines()[0].removeprefix("LEAN_PATH "))')"
JOBS=2 bash replay.sh ../higher-clean/olean modules
bash replay.sh ../higher-clean/olean external ../higher-export
```
