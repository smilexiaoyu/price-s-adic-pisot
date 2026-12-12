# Source provenance

The geometry modules in `Adic/`, the entry point `Adic.lean` and three audit files were developed for this request. The proof builds on the supplied PRICE and common-matrix developments. Adaptations include the compact prefix lift, the projected-frequency argument, the bounded integral pool, the return estimates and the uniform matching argument. The p-primary construction uses Mathlib's p-adic integers. The review package contains no calls to external tactic services.

| Folder | Provenance |
| --- | --- |
| Price | 88 files from the supplied PRICE-Lean-20261211-revised.zip |
| CommonMatrix | 8 files from CommonMatrix-Sadic-Pisot-20261211.zip |
| PaperLib | 113 dependencies of the stationary proof in the [author's fork](https://github.com/smilexiaoyu/formal-papers/tree/9d6889d99f343e5644fd6a6493890c49bdd26c9e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution) |
| Nonunit | 21 files and one umbrella from the earlier nonunit common-matrix development |
| Adic | 30 new files for the mixed real and p-adic realization, tests included |

The hashes of all prior source files are in `verification/prior.sha256`. The files `verification/adic.sha256`, `verification/full.sha256` and `verification/examples.sha256` cover the new Lean sources and Lean toolchain. The prior sources are included unchanged. This geometry stage was developed with ChatGPT and checked on the user's Mac. No Codex CLI worker or subagent was used. This record documents formal verification and the local source boundary.
