set -e
echo "EXPORT $(date -u)"
leanexport Adic.TwoPrimes -- Prism.Frame.infinite_component Prism.TwoPrimes.two_places Prism.TwoPrimes.different Prism.TwoPrimes.all_orders > examples.ndjson
shasum -a 256 examples.ndjson >examples-export.sha256
echo "REPLAY $(date -u)"
python3 - <<'PY'
import subprocess, json, os, tempfile
options = dict(use_stdin=False,export_file_path=os.path.abspath("examples.ndjson"),
    permitted_axioms=["propext","Classical.choice","Quot.sound"],unpermitted_axiom_hard_error=True,
    num_threads=2,nat_extension=True,string_extension=True)
with tempfile.NamedTemporaryFile("w") as f:
    json.dump(options,f)
    f.flush()
    subprocess.run(["nanoda_bin",f.name],check=True)
PY
echo "NANODA SUCCESS $(date -u)"
