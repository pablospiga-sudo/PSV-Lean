#!/usr/bin/env bash
# Rebuild the project, check its statements and compare a fresh export byte for byte.
set -euo pipefail
cd "$(dirname "$0")"
bash check.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
targets=()
while IFS= read -r name; do
  targets+=("$name")
done < <(awk '/^#print axioms / {print $3}' audit/Axioms.lean
         awk 'NF {for (i=1;i<=NF;i++) print $i}' audit/Definitions.txt)
lake env leanexport PSV -- "${targets[@]}" > "$tmp/PSV.ndjson"
python3 -B audit/coverage.py "$tmp/PSV.ndjson"
gzip -dc certificate/PSV.ndjson.gz | cmp - "$tmp/PSV.ndjson"
echo 'The fresh export agrees byte for byte with the distributed proof.'
