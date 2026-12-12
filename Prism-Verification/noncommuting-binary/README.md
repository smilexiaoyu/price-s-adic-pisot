# Pure discrete spectrum for noncommuting binary S-adic systems

Let a finite family consist of entrywise positive 2×2 integer matrices. Suppose each matrix has nonzero determinant whose absolute value is strictly smaller than its smallest column sum. Then every two-sided legal S-adic shift with these incidence matrices is uniquely ergodic and has pure discrete spectrum. The matrices need not commute. Matrix switching and letter order within each substitution word are arbitrary. Both unimodular and non-unimodular generators may occur together.

- [Lean theorem](release/Moving/Main.lean): Drift.finite_family and Drift.pair.
- [Written proof (Chinese)](release/Proof-ZH.md) and [detailed reproduction instructions](release/README.md).
- [Axiom audit](release/evidence/audit.log), [checker results](release/evidence/external.log), and [exact finite regression](release/regression/README.zh.md).

This PR is stacked on #6 at 5943fec159dcb8c269c8e9be3d36d1c724c6bc9c. It reuses the pinned baseline instead of duplicating its proofs or compiled files.

    python3 prepare.py /path/outside/checkout/moving-pisot-repro
    cd /path/outside/checkout/moving-pisot-repro
    python3 check.py
    JOBS=3 lake env python3 verify.py ../moving-fresh

The recorded validation includes 280 local Lean 4.36.0 modules rebuilt on macOS, 35 standard-axiom audits, 19 new-module replays, and Nanoda checking four roots and their dependencies (63,054 declarations). The theorem is about the binary symbolic shift. It does not claim geometric conjugacy or a tiling result. No Linux or six-checker replay is claimed.
