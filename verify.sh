#!/usr/bin/env bash
# Replay the distributed proof without fetching mathlib or compiling any project files.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bin="$(lean --print-prefix)/bin"
version=$("$bin/lean" --version)
echo "$version"
case "$version" in
  *"version 4.37.1,"*) ;;
  *) echo "Use the Lean 4.37.1 distribution specified in lean-toolchain." >&2; exit 1 ;;
esac
test -x "$bin/leanchecker"
test -x "$bin/nanoda_bin"
gzip -dc certificate/PSV.ndjson.gz > "$tmp/PSV.ndjson"
(
  cd "$tmp"
  if command -v sha256sum >/dev/null; then
    sha256sum -c "$root/certificate/PROOF.sha256"
  else
    shasum -a 256 -c "$root/certificate/PROOF.sha256"
  fi
)
python3 -B audit/coverage.py "$tmp/PSV.ndjson"
echo 'Replaying the exported declarations with leanchecker.'
"$bin/leanchecker" --from-export "$tmp/PSV.ndjson"
echo 'Replaying the same declarations with Nanoda.'
"$bin/nanoda_bin" certificate/nanoda.json < "$tmp/PSV.ndjson"
echo 'Both proof replays completed.'
