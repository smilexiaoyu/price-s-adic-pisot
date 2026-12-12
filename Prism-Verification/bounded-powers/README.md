# Bounded-power S-adic Pisot systems

Let \(M\) be a primitive nonnegative integer matrix with irreducible Pisot characteristic polynomial, on an alphabet of at least two letters. If the incidence matrix at level \(k\) is \(M^{q_k}\) with \(1 \le q_k \le Q\) for a fixed finite \(Q\), the two-sided legal shift has a unique invariant probability measure and pure discrete spectrum. The directive and word orders are arbitrary. Both unimodular and non-unimodular matrices are covered.

- [Main Lean statements](release/Powers/Main.lean) and [arbitrary finite alphabets](release/Powers/Alphabet.lean)
- [Written proof (Chinese)](release/Proof-ZH.md)
- [Clean-build records](release/evidence/base.log), [axiom audit](release/evidence/audit.log) and [exact finite regression](release/regression/README.zh.md)

## Reproduce

This is a small addition to Prism, pinned to commit 464c51b1c25b05bbb07331b8f6670e20ea016559. The preparation step reuses the existing source tree, checks every file against the release manifest and makes a standalone package. From this directory, with Python 3.9 or later:

    python3 prepare.py /path/outside/checkout/bounded-powers-repro
    cd /path/outside/checkout/bounded-powers-repro
    python3 check.py

The last command verifies the supplied source hashes and records, and reruns the finite regression without Lean. To repeat the project build with Lean 4.36.0, use the locked dependencies as documented in the [standalone README](release/README.md), then run:

    lake env python3 verify.py ../bounded-powers-fresh

The recorded macOS build checked all 240 project modules with pinned external dependency caches. The 13 audited declarations depend only on the three standard Lean axioms. Linux and six-checker replay have not been run for this extension. The result concerns the symbolic shift, not unbounded powers, unrelated varying matrices, or a new geometric tiling theorem.
