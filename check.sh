#!/usr/bin/env bash
# Run after fetching the pinned mathlib release and its cache.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
lake build PSV
python3 -B audit/inventory.py > "$tmp/Axioms.lean"
diff -u audit/Axioms.lean "$tmp/Axioms.lean"
check_output() {
  lake env lean -DwarningAsError=true "audit/$1.lean" > "$tmp/$2.txt"
  diff -u "audit/$2.txt" "$tmp/$2.txt"
}
check_output Inspect Statements
check_output Review12 Review
check_output Axioms Dependencies
if grep -Ev "^'PSV[.][^']+' (depends on axioms: \[(Classical[.]choice|propext|Quot[.]sound)(, (Classical[.]choice|propext|Quot[.]sound))*\]|does not depend on any axioms)$" "$tmp/Dependencies.txt"; then
  echo 'Unexpected dependency or output.' >&2
  exit 1
fi
test "$(grep -c '^#print axioms ' audit/Axioms.lean)" -eq "$(wc -l < "$tmp/Dependencies.txt")"
echo "Checked $(wc -l < "$tmp/Dependencies.txt" | tr -d ' ') public theorem reports."
