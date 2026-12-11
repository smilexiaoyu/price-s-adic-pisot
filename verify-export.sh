#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
lake build Price
lake env lean -j1 -DwarningAsError=true Audit.lean > replay-axioms.txt
cmp replay-axioms.txt proof-axioms.txt
lake env leanexport Price -- $(awk '/^#print axioms / {print $3}' Audit.lean) >proof.ndjson
wc -c proof.ndjson
shasum -a 256 proof.ndjson
lake check --paranoid --json --from-export=proof.ndjson "$@"
