set -e
lean -j2 -DwarningAsError=true -o Adic/TwoPrimes.olean Adic/TwoPrimes.lean
lean -j2 -DwarningAsError=true AuditExamples.lean > examples-axioms.log
shasum -a 256 Adic/Nontrivial.lean Adic/TwoPrimes.lean AuditExamples.lean > examples.sha256
shasum -a 256 Adic/Nontrivial.olean Adic/TwoPrimes.olean > examples-objects.sha256
cat examples-axioms.log
