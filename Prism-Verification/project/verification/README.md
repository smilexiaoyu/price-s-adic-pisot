# Verification record

## Source and build

The geometry code was compiled on arm64 macOS with Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The pinned Mathlib revision is recorded in the Lake manifest. The new proof lives in 30 modules in `Adic/` with one umbrella and three audit files. The earlier source closure contains 231 Lean files. In all, the archive supplies 265 Lean files. None of these counts includes Mathlib.

The verification directory on the Mac was separate from the exploratory directory. It was first populated with the new source files, and new modules were compiled there with the warning-as-error option. Existing dependency objects were reused from the earlier independent build of the common-matrix proof. We compared all 231 earlier sources and their compiled objects against the earlier rebuild manifests. The three additional modules in the earlier supplementary manifest were checked along with the 228 in the original manifest. This was not a fresh compilation of Mathlib or of the 231 earlier modules in this turn.

The initial eighteen geometry modules appear in `first.log`. The next three are in `second.log`. `Adic/Theorem.lean` compiled with exit code zero and no diagnostic output (`third.log`). `final.log` records the main package, `full.log` the volume extension and `examples.log` the final tests. The latter use `Adic/Nontrivial.lean` compiled separately before the two-prime example. The files `*.sha256` record the input sources, the compiled objects or the exported terms as indicated by their names. Hashes of compiled objects depend on the build environment.

The audit files print the types of the main conclusions and inspect 19 declarations, all using only a subset of `propext`, `Classical.choice` and `Quot.sound`. See `axioms.log`, `full-axioms.log` and `examples-axioms.log`. The proof also uses previously established theorems from the included projects and Mathlib.

## Replay scope

All six checks passed on each of the first two exports. The lean4lean counts were 62,529 and 62,507 declarations respectively. The third export passed Nanoda. The two principal checks covered the theorem statements with their proof dependencies, irrespective of which previously built objects were used to produce the exports.

| Export | Root declarations | Recorded execution |
| --- | --- | --- |
| `explicit.ndjson` | `Prism.explicit_real_padic`, `Prism.all_directives`, `Prism.Frame.realPadic`, `Prism.determinant_two`, `Prism.unary_obstruction` | Lake paranoid replay in `paranoid.log` and `final.exit` |
| `full.ndjson` | `Prism.full`, `Prism.Frame.mass_formula` | Standalone invocations of the six checkers in `scripts/local_replay.py`, with `replay.log`, `replay.exit` and the individual `full-*.log` files |
| `examples.ndjson` | Infinitude of the local factors, the set of primes for determinant six, distinctness and the arbitrary-order test | Nanoda run in `examples-replay.log` and `examples-replay.exit` |

The six checkers are Lean default, Lean paranoid, lean4lean, Nanoda, con-leche and con-ron. The latter two ran in verified mode. Their handling of built-in declarations may give different counts from lean4lean. Checker output is retained, including any warnings. Silent success yields empty log files for some executables. The two principal exports are distinct because the second extends the theorem with the direct measure-preserving tile exchange and volume formula while the first also exports the edge cases. The large NDJSON files, build caches and compiled objects are omitted from the portable archive. The exact export hashes are included.

## Trust boundary and reproduction

The package was also checked with `lake --no-build check-build`. The Git revisions of all nine dependencies matched the manifest. The three audit files were run again under `lake --no-build env lean` with the compiled objects on `LEAN_PATH`. Their outputs matched the original audit logs byte for byte. See `package-test.log`. Lake's dependency scan also issues migration suggestions for files that import Mathlib without the module-system header. The build recipe leaves the earlier sources unchanged.

The Mac lacks Linux bubblewrap. The Lake invocations on these locally produced exports ran without sandbox isolation. The resulting warning is present in the logs. These checks replay the serialized Lean declarations. They do not certify a sandboxed build of the entire source tree, the provenance of the source by themselves, or an informal mathematical interpretation. The verification shell transcripts are retained as records of the local session. For other machines the recommended path is the source rebuild in the project README, using the default Lake sandbox and a compatible Linux environment.

Run `python3 scripts/check_evidence.py` to check the packaged source and evidence. This inspects files, hashes, exit codes, the import graph and the axiom lists. Use `python3 scripts/review.py --paranoid` for a new build and kernel replay of the two principal exports. The supplementary script in this directory records how the additional examples were checked separately.
