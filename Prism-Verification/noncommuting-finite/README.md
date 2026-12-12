# Finite-alphabet noncommuting S-adic Pisot spectrum

Lean 4.36.0. This overlay extends the [pinned PR #7 baseline](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/2af66a40fc7cc97a861e57e1d6a082291f8f95ba/Prism-Verification/noncommuting-binary) without duplicating its 280 Lean sources.

## Result

For any finite alphabet of size at least two, fix a finite family of nonsingular integer incidence matrices. Suppose that for some positive block length, every ordered product P of that length is entrywise positive, and the maximum absolute column sum of its second compound matrix is strictly less than the smallest column sum of P. Then every directive with incidences in that family, allowing arbitrary switching and all image-word orders, has a uniquely ergodic original two-sided shift with pure discrete spectrum.

- `Sadic.finite_alphabet` and `Sadic.finite_family`: main statements.
- `Sadic.Example.all_orders`: a noncommuting three-letter example with determinants 2 and 3. Both one-step matrices fail the criterion; all four ordered length-two products pass.
- `Sadic.binary_finite_family`: recovers the binary one-step theorem.

The result does not assert the unrestricted S-adic Pisot conjecture or a geometric tiling theorem.

## Reproduce

The sources and complete Chinese proof are in `release/Higher/` and [Proof-ZH.md](release/Proof-ZH.md). [Verification.md](release/Verification.md) separates the fresh rebuild and the independent check from the offline receipt check.

```sh
python3 Prism-Verification/noncommuting-finite/prepare.py /absolute/path/to/higher-source
cd /absolute/path/to/higher-source
python3 check.py
python3 verify.py ../higher-clean /absolute/path/to/locked/.lake/packages
```

The output directories must be new. The rebuild uses Lean 4.36.0 and the existing external packages at the exact revisions in `lake-manifest.json`. It does not reuse any project objects. For optional checker replays, see `replay.sh` and `Verification.md`.
