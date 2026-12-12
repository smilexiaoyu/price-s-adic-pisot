# Pure discrete spectrum for commuting Pisot matrix families

A two-sided legal S-adic shift is uniquely ergodic and has pure discrete spectrum when its incidence matrices are drawn, in arbitrary order, from a finite pairwise commuting family of primitive nonnegative integer matrices with irreducible Pisot characteristic polynomials. Orders within the substitution words are arbitrary. The result includes unimodular, non-unimodular, and mixed families. It does not require the substitutions themselves to commute.

- [Main Lean theorem](release/Commute/Main.lean): `Twin.finite_family` and `Twin.commuting_pair`
- [Written proof (Chinese)](release/Proof-ZH.md) and [full validation notes](release/README.md)
- [Axiom audit](release/evidence/audit.log) and [exact regression](release/regression/README.zh.md)

This PR is stacked on #5 at `4a46aca2a1b20aa8d3964855c41b9f64bb81592a`. It adds only the changed files; the verified baseline is reused without copying its source files.

Run from this directory (Python 3.10+):

    python3 prepare.py /path/outside/checkout/commuting-pisot-repro
    cd /path/outside/checkout/commuting-pisot-repro
    python3 check.py

Use `python3 check.py --all` to re-run the larger finite regression and follow the [standalone README](release/README.md) to rebuild or replay the proof. The recorded validation includes 261 project modules built with Lean 4.36.0 on macOS, 37 standard-axiom audits, Lean kernel replay, and Nanoda replay. It does not claim a Linux build, a six-checker pass, geometric conjugacy, or a tiling result.
