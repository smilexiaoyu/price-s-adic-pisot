set -e
for i in Adic/Checks Adic/Coordinates Adic; do
  echo "$i $(date -u)"
  lean -j4 -DwarningAsError=true -o "$i.olean" "$i.lean"
done
lean -j4 -DwarningAsError=true Audit.lean >axioms.log
grep 'depends on axioms' axioms.log 
shasum -a 256 Adic/*.lean Adic.lean Audit.lean lean-toolchain > adic.sha256
shasum -a 256 Adic/*.olean Adic.olean >objects.sha256
echo "EXPORT $(date -u)"
leanexport Adic -- Prism.explicit_real_padic Prism.all_directives Prism.Frame.realPadic Prism.determinant_two Prism.unary_obstruction > explicit.ndjson
shasum -a 256 explicit.ndjson >export.sha256
wc -c explicit.ndjson
echo "REPLAY $(date -u)"
lake check --paranoid --json --from-export="$PWD/explicit.ndjson" --inadvisably-no-sandbox >paranoid.log 2>&1
echo "SUCCESS $(date -u)"
