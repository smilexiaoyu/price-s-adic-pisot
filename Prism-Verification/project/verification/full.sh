set -e
for i in Domain Measure Volume Full; do
 echo "BUILD $i $(date -u)"
 lean -j3 -DwarningAsError=true -o Adic/$i.olean Adic/$i.lean
done
lean -j3 -DwarningAsError=true AuditFull.lean >full-axioms.log
grep "depends on axioms" full-axioms.log
shasum -a 256 Adic/{Domain,Measure,Volume,Full}.lean AuditFull.lean >full.sha256
shasum -a 256 Adic/{Domain,Measure,Volume,Full}.olean >full-objects.sha256
echo "EXPORT $(date -u)"
leanexport Adic.Full -- Prism.full Prism.Frame.mass_formula > full.ndjson
shasum -a 256 full.ndjson >full-export.sha256
echo "READY $(date -u)"
