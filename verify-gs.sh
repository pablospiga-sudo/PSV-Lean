#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
if [ ! -f lake-manifest.json ]; then
  lake update
  lake exe cache get
fi
lake build PSV GS
for file in GS Statement All Inspect Axioms; do
  lake env lean -DwarningAsError=true "audit/$file.lean"
done
if [ "${1-}" = "--fresh" ]; then
  lake env leanchecker --fresh GS
  printf '%s\n' 'Fresh kernel replay passed for GS and its imports.'
fi
printf '%s\n' 'Build and audits passed.'
